import React, { useState, useEffect, useMemo, useCallback, useRef } from 'react';
import './App.css';

/* =========================================================================
   Constants & Deck Helpers
   ========================================================================= */

const SUITS = ['S', 'H', 'D', 'C'];
const SUIT_SYMBOL = { S: '♠', H: '♥', D: '♦', C: '♣' };
const SUIT_NAME = { S: 'Spades', H: 'Hearts', D: 'Diamonds', C: 'Clubs' };
const STORAGE_KEY_STANDARD = 'factors_solitaire_stats_standard_v1';
const STORAGE_KEY_HARD = 'factors_solitaire_stats_hard_v1';
const STORAGE_KEY_DAILY_WINS = 'factors_solitaire_daily_wins_v1';
const DEFAULT_STATS = { played: 0, wins: 0, streak: 0, maxStreak: 0, bestLeft: null };
const DAILY_SEED_CACHE = new Map();

function rankChar(rank) {
  if (rank === 1) return 'A';
  if (rank === 11) return 'J';
  if (rank === 12) return 'Q';
  if (rank === 13) return 'K';
  return String(rank);
}

function isWildRank(rank) {
  return rank === 1 || rank >= 11;
}

function isRedSuit(suit) {
  return suit === 'H' || suit === 'D';
}

function rankToByte(rank) {
  return isWildRank(rank) ? 0 : rank;
}

function byteToKeyChar(b) {
  if (b === 0) return 'W';
  if (b === 10) return 'T';
  return String(b);
}

function formatCardText(card) {
  return `${card.char}${SUIT_SYMBOL[card.suit]}`;
}

function formatSeedCode(seed) {
  return `#${(seed >>> 0).toString(16).toUpperCase().padStart(8, '0')}`;
}

function parseDealInput(raw) {
  const trimmed = raw.trim();
  if (!trimmed) {
    return { error: 'Enter a deal code (e.g. #A3F19C2B) or a daily date (e.g. 2026-12-30).' };
  }

  const dailyMatch = trimmed.match(/^(?:daily\s+)?(\d{4})-(\d{2})-(\d{2})$/i);
  if (dailyMatch) {
    const [, yStr, mStr, dStr] = dailyMatch;
    const year = Number(yStr);
    const month = Number(mStr);
    const day = Number(dStr);
    const dt = new Date(Date.UTC(year, month - 1, day));
    if (
      dt.getUTCFullYear() !== year ||
      dt.getUTCMonth() !== month - 1 ||
      dt.getUTCDate() !== day
    ) {
      return { error: 'Invalid calendar date. Use YYYY-MM-DD (e.g. 2026-12-30).' };
    }
    return { type: 'daily', dateKey: `${yStr}-${mStr}-${dStr}` };
  }

  const hexMatch = trimmed.match(/^(?:#|0x)?([0-9a-f]{1,8})$/i);
  if (hexMatch) {
    const seed = parseInt(hexMatch[1], 16) >>> 0;
    return { type: 'hex', seed, label: formatSeedCode(seed) };
  }

  return {
    error: 'Unrecognized code. Enter up to 8 hex digits (e.g. #A3F19C2B) or a daily date (e.g. Daily 2026-12-30).',
  };
}

async function copyTextToClipboard(text) {
  if (
    navigator.clipboard &&
    typeof navigator.clipboard.writeText === 'function' &&
    window.isSecureContext
  ) {
    try {
      await navigator.clipboard.writeText(text);
      return true;
    } catch {
      // Fall through to legacy textarea fallback
    }
  }
  const textarea = document.createElement('textarea');
  textarea.value = text;
  textarea.setAttribute('readonly', '');
  textarea.style.position = 'fixed';
  textarea.style.top = '-9999px';
  textarea.style.left = '-9999px';
  document.body.appendChild(textarea);
  textarea.select();
  textarea.setSelectionRange(0, text.length);
  let ok = false;
  try {
    ok = document.execCommand('copy');
  } catch {
    ok = false;
  }
  document.body.removeChild(textarea);
  return ok;
}

function getPositionKey(piles, wildCount, hardMode) {
  return `${hardMode ? 'H' : 'S'}|${wildCount}|${piles.map((p) => p.map((c) => c.id).join(',')).join('|')}`;
}

/* =========================================================================
   Deterministic PRNG & Dealing
   ========================================================================= */

function mulberry32(seed) {
  let a = seed >>> 0;
  return function () {
    a |= 0;
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function hashStringSeed(str) {
  let h = 2166136261 >>> 0;
  for (let i = 0; i < str.length; i++) {
    h ^= str.charCodeAt(i);
    h = Math.imul(h, 16777619) >>> 0;
  }
  return h >>> 0;
}

function getLocalDateKey() {
  const d = new Date();
  const y = d.getFullYear();
  const m = String(d.getMonth() + 1).padStart(2, '0');
  const day = String(d.getDate()).padStart(2, '0');
  return `${y}-${m}-${day}`;
}

function randomSeed() {
  return (Math.floor(Math.random() * 0xffffffff) ^ Date.now()) >>> 0;
}

function buildShuffledPiles(seed) {
  const deck = [];
  for (const suit of SUITS) {
    for (let rank = 1; rank <= 13; rank++) {
      deck.push({
        id: `${rank}${suit}`,
        rank,
        suit,
        char: rankChar(rank),
        byte: rankToByte(rank),
      });
    }
  }
  const rng = mulberry32(seed);
  for (let i = deck.length - 1; i > 0; i--) {
    const j = Math.floor(rng() * (i + 1));
    const tmp = deck[i];
    deck[i] = deck[j];
    deck[j] = tmp;
  }
  // Index 0 = front (playable card); Index 12 = deepest buried card.
  return [
    deck.slice(0, 13),
    deck.slice(13, 26),
    deck.slice(26, 39),
    deck.slice(39, 52),
  ];
}

/* =========================================================================
   Core Game Engine (mirrors Game.java / FastGameState.java)
   ========================================================================= */

function sweepState(rawPiles, rawWilds, rawCompleted) {
  const piles = rawPiles.map((p) => p.slice());
  const wildCards = rawWilds.slice();
  const completedCards = rawCompleted.slice();
  const collectedWilds = [];
  const autoClearedSevens = [];

  for (let p = 0; p < 4; p++) {
    while (piles[p].length > 0) {
      const front = piles[p][0];
      if (isWildRank(front.rank)) {
        wildCards.push(piles[p].shift());
        collectedWilds.push(front);
      } else if (front.rank === 7) {
        completedCards.push(piles[p].shift());
        autoClearedSevens.push(front);
      } else {
        break;
      }
    }
  }

  return { piles, wildCards, completedCards, collectedWilds, autoClearedSevens };
}

function createInitialState(seed, hardMode, dealType = 'random', label = null, dailyDateKey = null) {
  const rawPiles = buildShuffledPiles(seed);
  const swept = sweepState(rawPiles, [], []);
  const sweptBits = [];
  if (swept.collectedWilds.length > 0) {
    sweptBits.push(`Collected ${swept.collectedWilds.map(formatCardText).join(', ')}`);
  }
  if (swept.autoClearedSevens.length > 0) {
    sweptBits.push(`Auto-cleared ${swept.autoClearedSevens.map(formatCardText).join(', ')}`);
  }
  const initialNotice =
    sweptBits.length > 0
      ? `Initial sweep: ${sweptBits.join(' · ')}.`
      : 'Initial deal ready — no exposed Wilds or 7s.';

  return {
    seed,
    dealType,
    dealLabel: label || formatSeedCode(seed),
    dailyDateKey,
    hardMode,
    piles: swept.piles,
    wildCards: swept.wildCards,
    completedCards: swept.completedCards,
    turn: 0,
    lastNotice: initialNotice,
    history: [],
  };
}

function enumerateMoves(piles, wildCards, hardMode) {
  const available = [];
  for (let p = 0; p < 4; p++) {
    if (piles[p].length > 0) {
      available.push({ pileIndex: p, card: piles[p][0] });
    }
  }
  const byRank = (r) => available.filter((x) => x.card.rank === r);
  const wildCount = wildCards.length;
  const moves = [];
  const seen = new Set();

  const pushMove = (targetRank, items, wildsUsed, tag) => {
    let pileMask = 0;
    for (const item of items) pileMask |= 1 << item.pileIndex;
    const key = `${pileMask}:${wildsUsed}`;
    if (seen.has(key)) return;
    seen.add(key);

    moves.push({
      id: key,
      targetRank,
      pileMask,
      pileIndices: items.map((x) => x.pileIndex),
      cards: items.map((x) => x.card),
      wildsUsed,
      wildCardsUsed: wildCards.slice(0, wildsUsed),
      tag,
    });
  };

  const twos = byRank(2);
  const threes = byRank(3);
  const fours = byRank(4);
  const fives = byRank(5);
  const sixes = byRank(6);
  const eights = byRank(8);
  const nines = byRank(9);
  const tens = byRank(10);

  // Primes played solo
  for (const x of twos) pushMove(2, [x], 0, 'Solo');
  for (const x of threes) pushMove(3, [x], 0, 'Solo');
  for (const x of fives) pushMove(5, [x], 0, 'Solo');

  // 4
  for (const x of fours) {
    if (hardMode) {
      if (wildCount >= 2) pushMove(4, [x], 2, '2 Wilds');
      if (wildCount >= 1) {
        for (const t of twos) pushMove(4, [x, t], 1, 'Wild');
      }
      for (let i = 0; i < twos.length; i++) {
        for (let j = i + 1; j < twos.length; j++) {
          pushMove(4, [x, twos[i], twos[j]], 0, '2×2');
        }
      }
    } else {
      if (wildCount >= 1) pushMove(4, [x], 1, 'Wild');
      for (const t of twos) pushMove(4, [x, t], 0, 'Pair');
    }
  }

  // 9
  for (const x of nines) {
    if (hardMode) {
      if (wildCount >= 2) pushMove(9, [x], 2, '2 Wilds');
      if (wildCount >= 1) {
        for (const th of threes) pushMove(9, [x, th], 1, 'Wild');
      }
      for (let i = 0; i < threes.length; i++) {
        for (let j = i + 1; j < threes.length; j++) {
          pushMove(9, [x, threes[i], threes[j]], 0, '3×3');
        }
      }
    } else {
      if (wildCount >= 1) pushMove(9, [x], 1, 'Wild');
      for (const th of threes) pushMove(9, [x, th], 0, 'Pair');
    }
  }

  // 6
  for (const x of sixes) {
    if (wildCount >= 2) pushMove(6, [x], 2, '2 Wilds');
    if (wildCount >= 1) {
      for (const t of twos) pushMove(6, [x, t], 1, 'Wild');
      for (const th of threes) pushMove(6, [x, th], 1, 'Wild');
    }
    for (const t of twos) {
      for (const th of threes) {
        pushMove(6, [x, t, th], 0, '2×3');
      }
    }
  }

  // 8 (includes 8 + 2 + 2 + 2)
  for (const x of eights) {
    if (wildCount >= 2) pushMove(8, [x], 2, '2 Wilds');
    if (wildCount >= 1) {
      for (const t of twos) pushMove(8, [x, t], 1, 'Wild');
      for (const f of fours) pushMove(8, [x, f], 1, 'Wild');
    }
    for (const t of twos) {
      for (const f of fours) {
        pushMove(8, [x, t, f], 0, '2×4');
      }
    }
    for (let i = 0; i < twos.length; i++) {
      for (let j = i + 1; j < twos.length; j++) {
        for (let k = j + 1; k < twos.length; k++) {
          pushMove(8, [x, twos[i], twos[j], twos[k]], 0, 'Triple-2');
        }
      }
    }
  }

  // 10
  for (const x of tens) {
    if (wildCount >= 2) pushMove(10, [x], 2, '2 Wilds');
    if (wildCount >= 1) {
      for (const t of twos) pushMove(10, [x, t], 1, 'Wild');
      for (const fv of fives) pushMove(10, [x, fv], 1, 'Wild');
    }
    for (const t of twos) {
      for (const fv of fives) {
        pushMove(10, [x, t, fv], 0, '2×5');
      }
    }
  }

  // Sort: composite targets descending (natural combos before wild combos), solo primes last
  moves.sort((a, b) => {
    const aSolo = a.tag === 'Solo' ? 1 : 0;
    const bSolo = b.tag === 'Solo' ? 1 : 0;
    if (aSolo !== bSolo) return aSolo - bSolo;
    if (a.targetRank !== b.targetRank) return b.targetRank - a.targetRank;
    if (a.wildsUsed !== b.wildsUsed) return a.wildsUsed - b.wildsUsed;
    if (a.cards.length !== b.cards.length) return a.cards.length - b.cards.length;
    return a.pileMask - b.pileMask;
  });

  return moves;
}

function applyMoveToState(state, move) {
  const snapshot = {
    piles: state.piles.map((p) => p.slice()),
    wildCards: state.wildCards.slice(),
    completedCards: state.completedCards.slice(),
    turn: state.turn,
    lastNotice: state.lastNotice,
  };

  const nextPiles = state.piles.map((p) => p.slice());
  const usedCards = [];
  for (const idx of move.pileIndices) {
    usedCards.push(nextPiles[idx].shift());
  }
  const spentWilds = state.wildCards.slice(0, move.wildsUsed);
  const remainingWilds = state.wildCards.slice(move.wildsUsed);
  const nextCompleted = state.completedCards.concat(usedCards, spentWilds);

  const swept = sweepState(nextPiles, remainingWilds, nextCompleted);
  const playedStr = usedCards.concat(spentWilds).map(formatCardText).join(' + ');
  const parts = [`Played ${playedStr}`];
  if (swept.collectedWilds.length > 0) {
    parts.push(`Wild +${swept.collectedWilds.map(formatCardText).join(', ')}`);
  }
  if (swept.autoClearedSevens.length > 0) {
    parts.push(`Auto-cleared ${swept.autoClearedSevens.map(formatCardText).join(', ')}`);
  }

  return {
    ...state,
    piles: swept.piles,
    wildCards: swept.wildCards,
    completedCards: swept.completedCards,
    turn: state.turn + 1,
    lastNotice: parts.join(' · '),
    history: [...state.history, snapshot],
  };
}

function computeHelperSurplus(piles, wildReserveCount, hardMode) {
  const c = new Int32Array(11);
  for (let p = 0; p < 4; p++) {
    const pile = piles[p];
    for (let i = 0; i < pile.length; i++) {
      c[pile[i].byte]++;
    }
  }
  const totalHelpers = wildReserveCount + c[0] + c[2] + c[3] + c[5];
  const paired4s = Math.min(c[4], c[8]);
  const unpaired4s = c[4] - paired4s;
  const factorPerSquare = hardMode ? 2 : 1;
  const neededHelpers =
    factorPerSquare * c[9] +
    2 * c[6] +
    2 * c[10] +
    2 * c[8] -
    paired4s +
    factorPerSquare * unpaired4s;
  return totalHelpers - neededHelpers;
}

/* =========================================================================
   Client-Side Winnability Solver (DFS + Canonical Pruning)
   ========================================================================= */

function computeFastSurplus(bPiles, heads, wildCount, hardMode) {
  const c = new Int32Array(11);
  for (let p = 0; p < 4; p++) {
    const pile = bPiles[p];
    for (let i = heads[p]; i < pile.length; i++) {
      c[pile[i]]++;
    }
  }
  const totalHelpers = wildCount + c[0] + c[2] + c[3] + c[5];
  const paired4s = Math.min(c[4], c[8]);
  const unpaired4s = c[4] - paired4s;
  const factorPerSquare = hardMode ? 2 : 1;
  const neededHelpers =
    factorPerSquare * c[9] +
    2 * c[6] +
    2 * c[10] +
    2 * c[8] -
    paired4s +
    factorPerSquare * unpaired4s;
  return totalHelpers - neededHelpers;
}

function fastSweep(bPiles, heads, wildCount) {
  const nh = [heads[0], heads[1], heads[2], heads[3]];
  let nw = wildCount;
  for (let p = 0; p < 4; p++) {
    const pile = bPiles[p];
    while (nh[p] < pile.length) {
      const card = pile[nh[p]];
      if (card === 0) {
        nw++;
        nh[p]++;
      } else if (card === 7) {
        nh[p]++;
      } else {
        break;
      }
    }
  }
  return [nh, nw];
}

function canonicalKey(bPiles, heads, wildCount) {
  const s = new Array(4);
  for (let p = 0; p < 4; p++) {
    const pile = bPiles[p];
    let str = '';
    for (let i = heads[p]; i < pile.length; i++) {
      str += byteToKeyChar(pile[i]);
    }
    s[p] = str;
  }
  s.sort();
  return `${wildCount}|${s[0]},${s[1]},${s[2]},${s[3]}`;
}

function fastEnumerateMoves(bPiles, heads, wildCount, hardMode) {
  const rankPiles = [[], [], [], [], [], [], [], [], [], [], []];
  for (let p = 0; p < 4; p++) {
    if (heads[p] < bPiles[p].length) {
      rankPiles[bPiles[p][heads[p]]].push(p);
    }
  }
  const moves = [];
  const seen = new Set();
  const add = (mask, wu) => {
    const k = (mask << 3) | wu;
    if (seen.has(k)) return;
    seen.add(k);
    moves.push([mask, wu]);
  };

  const twos = rankPiles[2];
  const threes = rankPiles[3];
  const fours = rankPiles[4];
  const fives = rankPiles[5];

  for (const p of twos) add(1 << p, 0);
  for (const p of threes) add(1 << p, 0);
  for (const p of fives) add(1 << p, 0);

  for (const p4 of fours) {
    const b4 = 1 << p4;
    if (hardMode) {
      if (wildCount >= 2) add(b4, 2);
      if (wildCount >= 1) {
        for (const p2 of twos) add(b4 | (1 << p2), 1);
      }
      for (let i = 0; i < twos.length; i++) {
        for (let j = i + 1; j < twos.length; j++) {
          add(b4 | (1 << twos[i]) | (1 << twos[j]), 0);
        }
      }
    } else {
      if (wildCount >= 1) add(b4, 1);
      for (const p2 of twos) add(b4 | (1 << p2), 0);
    }
  }

  for (const p9 of rankPiles[9]) {
    const b9 = 1 << p9;
    if (hardMode) {
      if (wildCount >= 2) add(b9, 2);
      if (wildCount >= 1) {
        for (const p3 of threes) add(b9 | (1 << p3), 1);
      }
      for (let i = 0; i < threes.length; i++) {
        for (let j = i + 1; j < threes.length; j++) {
          add(b9 | (1 << threes[i]) | (1 << threes[j]), 0);
        }
      }
    } else {
      if (wildCount >= 1) add(b9, 1);
      for (const p3 of threes) add(b9 | (1 << p3), 0);
    }
  }

  for (const p6 of rankPiles[6]) {
    const b6 = 1 << p6;
    if (wildCount >= 2) add(b6, 2);
    if (wildCount >= 1) {
      for (const p2 of twos) add(b6 | (1 << p2), 1);
      for (const p3 of threes) add(b6 | (1 << p3), 1);
    }
    for (const p2 of twos) {
      for (const p3 of threes) add(b6 | (1 << p2) | (1 << p3), 0);
    }
  }

  for (const p8 of rankPiles[8]) {
    const b8 = 1 << p8;
    if (wildCount >= 2) add(b8, 2);
    if (wildCount >= 1) {
      for (const p2 of twos) add(b8 | (1 << p2), 1);
      for (const p4 of fours) add(b8 | (1 << p4), 1);
    }
    for (const p2 of twos) {
      for (const p4 of fours) add(b8 | (1 << p2) | (1 << p4), 0);
    }
    for (let i = 0; i < twos.length; i++) {
      for (let j = i + 1; j < twos.length; j++) {
        for (let k = j + 1; k < twos.length; k++) {
          add(b8 | (1 << twos[i]) | (1 << twos[j]) | (1 << twos[k]), 0);
        }
      }
    }
  }

  for (const p10 of rankPiles[10]) {
    const b10 = 1 << p10;
    if (wildCount >= 2) add(b10, 2);
    if (wildCount >= 1) {
      for (const p2 of twos) add(b10 | (1 << p2), 1);
      for (const p5 of fives) add(b10 | (1 << p5), 1);
    }
    for (const p2 of twos) {
      for (const p5 of fives) add(b10 | (1 << p2) | (1 << p5), 0);
    }
  }

  return moves;
}

function solvePosition(piles, wildCount, hardMode, maxNodes = 200000) {
  const bPiles = piles.map((p) => p.map((c) => c.byte));
  const startHeads = [0, 0, 0, 0];
  const dead = new Set();
  let nodes = 0;
  let hitLimit = false;
  let firstMove = null;

  function dfs(heads, wc, depth) {
    const rem =
      bPiles[0].length - heads[0] +
      bPiles[1].length - heads[1] +
      bPiles[2].length - heads[2] +
      bPiles[3].length - heads[3];
    if (rem === 0) return true;
    if (computeFastSurplus(bPiles, heads, wc, hardMode) < 0) return false;

    const key = canonicalKey(bPiles, heads, wc);
    if (dead.has(key)) return false;

    if (++nodes > maxNodes) {
      hitLimit = true;
      return false;
    }

    const rawMoves = fastEnumerateMoves(bPiles, heads, wc, hardMode);
    if (rawMoves.length === 0) {
      dead.add(key);
      return false;
    }

    const candidates = [];
    const seenChild = new Set();
    for (let i = 0; i < rawMoves.length; i++) {
      const [mask, wu] = rawMoves[i];
      const nextRaw = [
        heads[0] + (mask & 1 ? 1 : 0),
        heads[1] + (mask & 2 ? 1 : 0),
        heads[2] + (mask & 4 ? 1 : 0),
        heads[3] + (mask & 8 ? 1 : 0),
      ];
      const [nh, nw] = fastSweep(bPiles, nextRaw, wc - wu);
      const surplus = computeFastSurplus(bPiles, nh, nw, hardMode);
      if (surplus < 0) continue;
      const ck = canonicalKey(bPiles, nh, nw);
      if (seenChild.has(ck) || dead.has(ck)) continue;
      seenChild.add(ck);
      const nrem =
        bPiles[0].length - nh[0] +
        bPiles[1].length - nh[1] +
        bPiles[2].length - nh[2] +
        bPiles[3].length - nh[3];
      candidates.push({ mask, wu, nh, nw, surplus, nrem });
    }

    if (candidates.length === 0) {
      dead.add(key);
      return false;
    }

    candidates.sort((a, b) => {
      if (b.surplus !== a.surplus) return b.surplus - a.surplus;
      if (b.nw !== a.nw) return b.nw - a.nw;
      return a.nrem - b.nrem;
    });

    for (const cand of candidates) {
      if (dfs(cand.nh, cand.nw, depth + 1)) {
        if (depth === 0) firstMove = { pileMask: cand.mask, wildsUsed: cand.wu };
        return true;
      }
      if (hitLimit) return false;
    }

    dead.add(key);
    return false;
  }

  const won = dfs(startHeads, wildCount, 0);
  if (won) return { status: 'winnable', nodes, hintMove: firstMove };
  if (hitLimit) return { status: 'inconclusive', nodes, hintMove: null };
  return { status: 'unwinnable', nodes, hintMove: null };
}

/* =========================================================================
   Daily Deal Resolution (Deterministic & Guaranteed Winnable)
   ========================================================================= */

function resolveDailyDeal(dateKey, hardMode) {
  const modeTag = hardMode ? 'hard' : 'std';
  const cacheKey = `${dateKey}:${modeTag}`;
  const cached = DAILY_SEED_CACHE.get(cacheKey);
  if (cached) {
    return {
      candidate: createInitialState(
        cached.seed,
        hardMode,
        'daily',
        `Daily ${dateKey}`,
        dateKey
      ),
      result: cached.result,
      attempt: cached.attempt,
    };
  }

  const maxAttempts = hardMode ? 2000 : 200;
  const nodeCap = hardMode ? 60000 : 80000;

  for (let attempt = 1; attempt <= maxAttempts; attempt++) {
    // Keep attempt 1 identical to the original seed so already-winnable days stay unchanged
    const seedKey =
      attempt === 1
        ? `factors-${dateKey}-${modeTag}`
        : `factors-${dateKey}-${modeTag}-${attempt}`;
    const seed = hashStringSeed(seedKey);
    const candidate = createInitialState(
      seed,
      hardMode,
      'daily',
      `Daily ${dateKey}`,
      dateKey
    );
    if (enumerateMoves(candidate.piles, candidate.wildCards, hardMode).length === 0) {
      continue;
    }
    const result = solvePosition(
      candidate.piles,
      candidate.wildCards.length,
      hardMode,
      nodeCap
    );
    if (result.status === 'winnable') {
      DAILY_SEED_CACHE.set(cacheKey, { seed, result, attempt });
      return { candidate, result, attempt };
    }
  }

  // Safeguard only (miss probability < 1e-12 in Hard Mode at 2000 attempts)
  const fallbackSeed = hashStringSeed(`factors-${dateKey}-${modeTag}`);
  return {
    candidate: createInitialState(
      fallbackSeed,
      hardMode,
      'daily',
      `Daily ${dateKey}`,
      dateKey
    ),
    result: null,
    attempt: 0,
  };
}

/* =========================================================================
   Stats & Daily Completion Persistence
   ========================================================================= */

function loadStats(hardMode) {
  try {
    const raw = window.localStorage.getItem(hardMode ? STORAGE_KEY_HARD : STORAGE_KEY_STANDARD);
    if (!raw) return { ...DEFAULT_STATS };
    const parsed = JSON.parse(raw);
    return { ...DEFAULT_STATS, ...parsed };
  } catch {
    return { ...DEFAULT_STATS };
  }
}

function saveStats(hardMode, stats) {
  try {
    window.localStorage.setItem(
      hardMode ? STORAGE_KEY_HARD : STORAGE_KEY_STANDARD,
      JSON.stringify(stats)
    );
  } catch {
    // Ignore storage errors in private mode / restricted sandboxes
  }
}

function loadSolvedDailies() {
  try {
    const raw = window.localStorage.getItem(STORAGE_KEY_DAILY_WINS);
    if (!raw) return { standard: [], hard: [] };
    const parsed = JSON.parse(raw);
    return {
      standard: Array.isArray(parsed?.standard) ? parsed.standard : [],
      hard: Array.isArray(parsed?.hard) ? parsed.hard : [],
    };
  } catch {
    return { standard: [], hard: [] };
  }
}

function saveSolvedDailies(data) {
  try {
    window.localStorage.setItem(STORAGE_KEY_DAILY_WINS, JSON.stringify(data));
  } catch {
    // Ignore storage errors in private mode / restricted sandboxes
  }
}

/* =========================================================================
   Inline SVG Icons (Zero External Dependencies)
   ========================================================================= */

function IconShuffle() {
  return (
    <svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" strokeWidth="2.2" strokeLinecap="round" strokeLinejoin="round">
      <polyline points="16 3 21 3 21 8" />
      <line x1="4" y1="20" x2="21" y2="3" />
      <polyline points="21 16 21 21 16 21" />
      <line x1="15" y1="15" x2="21" y2="21" />
      <line x1="4" y1="4" x2="9" y2="9" />
    </svg>
  );
}

function IconSparkle() {
  return (
    <svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" strokeWidth="2.2" strokeLinecap="round" strokeLinejoin="round">
      <path d="M12 3l1.9 5.8L20 11l-6.1 2.2L12 19l-1.9-5.8L4 11l6.1-2.2z" />
    </svg>
  );
}

function IconCalendar() {
  return (
    <svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" strokeWidth="2.2" strokeLinecap="round" strokeLinejoin="round">
      <rect x="3" y="4" width="18" height="18" rx="2" ry="2" />
      <line x1="16" y1="2" x2="16" y2="6" />
      <line x1="8" y1="2" x2="8" y2="6" />
      <line x1="3" y1="10" x2="21" y2="10" />
    </svg>
  );
}

function IconCheck() {
  return (
    <svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" strokeWidth="2.8" strokeLinecap="round" strokeLinejoin="round">
      <polyline points="20 6 9 17 4 12" />
    </svg>
  );
}

function IconCopy() {
  return (
    <svg width="10" height="10" viewBox="0 0 24 24" fill="none" stroke="currentColor" strokeWidth="2.2" strokeLinecap="round" strokeLinejoin="round">
      <rect x="9" y="9" width="13" height="13" rx="2" ry="2" />
      <path d="M5 15H4a2 2 0 0 1-2-2V4a2 2 0 0 1 2-2h9a2 2 0 0 1 2 2v1" />
    </svg>
  );
}

function IconLoad() {
  return (
    <svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" strokeWidth="2.2" strokeLinecap="round" strokeLinejoin="round">
      <line x1="4" y1="9" x2="20" y2="9" />
      <line x1="4" y1="15" x2="20" y2="15" />
      <line x1="10" y1="3" x2="8" y2="21" />
      <line x1="16" y1="3" x2="14" y2="21" />
    </svg>
  );
}

function IconUndo() {
  return (
    <svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" strokeWidth="2.2" strokeLinecap="round" strokeLinejoin="round">
      <polyline points="9 14 4 9 9 4" />
      <path d="M20 20v-7a4 4 0 0 0-4-4H4" />
    </svg>
  );
}

function IconRestart() {
  return (
    <svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" strokeWidth="2.2" strokeLinecap="round" strokeLinejoin="round">
      <path d="M3 12a9 9 0 1 0 3-6.7L3 8" />
      <polyline points="3 3 3 8 8 8" />
    </svg>
  );
}

function IconHelp() {
  return (
    <svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" strokeWidth="2.2" strokeLinecap="round" strokeLinejoin="round">
      <circle cx="12" cy="12" r="10" />
      <path d="M9.09 9a3 3 0 0 1 5.83 1c0 2-3 3-3 3" />
      <line x1="12" y1="17" x2="12.01" y2="17" />
    </svg>
  );
}

function IconSearch() {
  return (
    <svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" strokeWidth="2.3" strokeLinecap="round" strokeLinejoin="round">
      <circle cx="11" cy="11" r="8" />
      <line x1="21" y1="21" x2="16.65" y2="16.65" />
    </svg>
  );
}

function IconLightbulb() {
  return (
    <svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" strokeWidth="2.2" strokeLinecap="round" strokeLinejoin="round">
      <path d="M9 18h6" />
      <path d="M10 22h4" />
      <path d="M15.09 14c.18-.98.65-1.74 1.41-2.5A4.65 4.65 0 0 0 18 8 6 6 0 0 0 6 8c0 1 .23 2.23 1.5 3.5A4.61 4.61 0 0 1 8.91 14" />
    </svg>
  );
}

function IconClose() {
  return (
    <svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" strokeWidth="2.4" strokeLinecap="round" strokeLinejoin="round">
      <line x1="18" y1="6" x2="6" y2="18" />
      <line x1="6" y1="6" x2="18" y2="18" />
    </svg>
  );
}

/* =========================================================================
   Load Deal Modal Component
   ========================================================================= */

function LoadDealModal({ currentHardMode, onLoad, onClose }) {
  const [inputValue, setInputValue] = useState('');
  const [targetHard, setTargetHard] = useState(currentHardMode);
  const [error, setError] = useState(null);
  const inputRef = useRef(null);

  useEffect(() => {
    inputRef.current?.focus();
  }, []);

  const handleSubmit = (e) => {
    e.preventDefault();
    const parsed = parseDealInput(inputValue);
    if (parsed.error) {
      setError(parsed.error);
      return;
    }
    onLoad(parsed, targetHard);
  };

  return (
    <div
      className="modal-backdrop"
      onClick={onClose}
      role="dialog"
      aria-modal="true"
      aria-label="Load specific deal"
    >
      <div className="modal-card modal-card--narrow" onClick={(e) => e.stopPropagation()}>
        <div className="modal-header">
          <div>
            <h2>Load Deal</h2>
            <p className="modal-subtitle">Paste a copied hex deal code or daily date</p>
          </div>
          <button type="button" className="icon-btn" onClick={onClose} aria-label="Close load deal dialog">
            <IconClose />
          </button>
        </div>

        <form className="modal-body load-form" onSubmit={handleSubmit}>
          <label className="load-label" htmlFor="deal-code-input">
            Deal Code or Daily Date
          </label>
          <input
            ref={inputRef}
            id="deal-code-input"
            type="text"
            className={`load-input${error ? ' is-invalid' : ''}`}
            value={inputValue}
            onChange={(e) => {
              setInputValue(e.target.value);
              if (error) setError(null);
            }}
            placeholder="#A3F19C2B or Daily 2026-12-30"
            autoComplete="off"
            spellCheck="false"
            autoCapitalize="characters"
            aria-invalid={error ? 'true' : 'false'}
          />
          {error && (
            <div className="load-error" role="alert">
              {error}
            </div>
          )}

          <div className="load-mode-row">
            <span className="load-label">Mode</span>
            <div className="mode-seg" role="group" aria-label="Rules mode for loaded deal">
              <button
                type="button"
                className={`mode-seg__btn${!targetHard ? ' is-active' : ''}`}
                onClick={() => setTargetHard(false)}
              >
                Standard
              </button>
              <button
                type="button"
                className={`mode-seg__btn mode-seg__btn--hard${targetHard ? ' is-active' : ''}`}
                onClick={() => setTargetHard(true)}
              >
                Hard Mode
              </button>
            </div>
          </div>

          <p className="load-help">
            Accepts 8-digit hex codes (with or without <code>#</code>) or dates like{' '}
            <code>2026-12-30</code>. Note that Standard and Hard Mode Daily deals use separate shuffles.
          </p>

          <div className="load-actions">
            <button type="button" className="btn" onClick={onClose}>
              Cancel
            </button>
            <button type="submit" className="btn btn--primary">
              Load Deal
            </button>
          </div>
        </form>
      </div>
    </div>
  );
}

/* =========================================================================
   Rules Modal Component
   ========================================================================= */

function RulesModal({ onClose, hardMode }) {
  return (
    <div className="modal-backdrop" onClick={onClose} role="dialog" aria-modal="true" aria-label="Factors rules">
      <div className="modal-card" onClick={(e) => e.stopPropagation()}>
        <div className="modal-header">
          <div>
            <h2>How to Play Factors</h2>
            <p className="modal-subtitle">Clear all four piles using prime and composite factor combinations</p>
          </div>
          <button className="icon-btn" onClick={onClose} aria-label="Close rules">
            <IconClose />
          </button>
        </div>

        <div className="modal-body">
          <div className="rules-grid">
            <div className="rules-box">
              <h3>Setup &amp; Automatic Sweep</h3>
              <ul>
                <li>A 52-card deck is dealt face-up into <strong>4 piles of 13</strong>. Suits never affect gameplay.</li>
                <li>Only the <strong>bottom (front)</strong> card of each pile is playable; buried cards stay visible for planning.</li>
                <li>At deal and after every move, any front <strong>A, J, Q, or K</strong> moves into your <strong>Wild Reserve</strong>, and any front <strong>7</strong> auto-clears to the Completed pile.</li>
              </ul>
            </div>
            <div className="rules-box">
              <h3>Win, Loss &amp; Surplus</h3>
              <ul>
                <li><strong>Win:</strong> Empty all four piles (unused Wilds in reserve still count as a win).</li>
                <li><strong>Loss:</strong> No legal moves remain while cards are still in the piles.</li>
                <li><strong>Helper Surplus:</strong> Starts at <strong>+4</strong>. Burning a solo prime costs 1; clearing a 4 without an 8 costs 2; using 8 + 2 + 2 + 2 spends 3. Below 0 is unwinnable.</li>
              </ul>
            </div>
          </div>

          <h3 className="rules-table-title">Clearing Requirements</h3>
          <div className="rules-table-wrap">
            <table className="rules-table">
              <thead>
                <tr>
                  <th>Rank(s)</th>
                  <th>Role</th>
                  <th>Legal Ways to Clear</th>
                </tr>
              </thead>
              <tbody>
                <tr>
                  <td><strong>A, J, Q, K</strong></td>
                  <td>Wild (16)</td>
                  <td>Auto-collected to Wild Reserve; replaces any single factor (2, 3, 4, or 5)</td>
                </tr>
                <tr>
                  <td><strong>7</strong></td>
                  <td>Auto-Clear (4)</td>
                  <td>Immediately moved to Completed pile when exposed</td>
                </tr>
                <tr>
                  <td><strong>2, 3, 5</strong></td>
                  <td>Prime Factor</td>
                  <td>Alone (1 card), or spent as a factor inside a composite move</td>
                </tr>
                <tr>
                  <td><strong>4</strong></td>
                  <td>Dual-Role Composite</td>
                  <td>4 + 2 or 4 + Wild &nbsp;<em>(or paired inside an 8 move)</em></td>
                </tr>
                <tr>
                  <td><strong>9</strong></td>
                  <td>Composite</td>
                  <td>9 + 3 or 9 + Wild</td>
                </tr>
                <tr>
                  <td><strong>6</strong></td>
                  <td>Composite</td>
                  <td>6 + 2 + 3, 6 + 2 + W, 6 + 3 + W, or 6 + 2W</td>
                </tr>
                <tr>
                  <td><strong>8</strong></td>
                  <td>Composite</td>
                  <td>8 + 2 + 4, 8 + 2 + W, 8 + 4 + W, 8 + 2W, or 8 + 2 + 2 + 2</td>
                </tr>
                <tr>
                  <td><strong>10</strong></td>
                  <td>Composite</td>
                  <td>10 + 2 + 5, 10 + 2 + W, 10 + 5 + W, or 10 + 2W</td>
                </tr>
              </tbody>
            </table>
          </div>

          <div className={`hard-mode-callout${hardMode ? ' hard-mode-callout--active' : ''}`}>
            <div className="hard-mode-callout__title">Optional Hard Mode</div>
            <p>
              In <strong>Hard Mode</strong>, <strong>4s</strong> and <strong>9s</strong> require <strong>two</strong> matching factors (or wilds) to clear: <code>4 + 2 + 2</code>, <code>4 + 2 + W</code>, <code>4 + 2W</code>, and <code>9 + 3 + 3</code>, <code>9 + 3 + W</code>, <code>9 + 2W</code>. That drops the helper surplus to <strong>0</strong> from the very first turn—only <strong>1.44%</strong> of deals are winnable (over 1 million benchmarked games).
            </p>
          </div>
        </div>
      </div>
    </div>
  );
}

/* =========================================================================
   Main Factors Application
   ========================================================================= */

export default function App() {
  const [hardMode, setHardMode] = useState(false);
  const [game, setGame] = useState(() => ({
    ...createInitialState(randomSeed(), false, 'random'),
    attemptId: 0,
  }));
  const [hoveredMoveId, setHoveredMoveId] = useState(null);
  const [pileFilter, setPileFilter] = useState(null);
  const [solverResult, setSolverResult] = useState(null);
  const [hintMoveId, setHintMoveId] = useState(null);
  const [hintUnavailable, setHintUnavailable] = useState(null);
  const [showRules, setShowRules] = useState(false);
  const [showLoadModal, setShowLoadModal] = useState(false);
  const [copiedDealLabel, setCopiedDealLabel] = useState(null);
  const [statusToast, setStatusToast] = useState(null);

  const statsByModeRef = useRef(null);
  if (statsByModeRef.current === null) {
    statsByModeRef.current = {
      standard: loadStats(false),
      hard: loadStats(true),
    };
  }
  const [stats, setStats] = useState(() => statsByModeRef.current.standard);
  const [todayKey, setTodayKey] = useState(() => getLocalDateKey());
  const [solvedDailies, setSolvedDailies] = useState(() => loadSolvedDailies());

  const nextAttemptIdRef = useRef(1);
  const recordedAttemptIdsRef = useRef(new Set());
  const latestGameRef = useRef({ game, isWon: false, isLost: false });
  const solverCacheRef = useRef({ key: null, result: null });

  const moves = useMemo(
    () => enumerateMoves(game.piles, game.wildCards, game.hardMode),
    [game.piles, game.wildCards, game.hardMode]
  );

  const remainingCards = useMemo(
    () => game.piles.reduce((sum, p) => sum + p.length, 0),
    [game.piles]
  );

  const helperSurplus = useMemo(
    () => computeHelperSurplus(game.piles, game.wildCards.length, game.hardMode),
    [game.piles, game.wildCards.length, game.hardMode]
  );

  const isWon = remainingCards === 0;
  const isLost = !isWon && moves.length === 0;
  const isDailyMode = game.dealType === 'daily';
  const isTodayDailySolved = solvedDailies[hardMode ? 'hard' : 'standard'].includes(todayKey);
  const isDealCopied = copiedDealLabel === game.dealLabel;

  const filteredMoves = useMemo(() => {
    if (pileFilter === null) return moves;
    return moves.filter((m) => m.pileIndices.includes(pileFilter));
  }, [moves, pileFilter]);

  const activeMove = useMemo(() => {
    if (hoveredMoveId) return moves.find((m) => m.id === hoveredMoveId) || null;
    return null;
  }, [hoveredMoveId, moves]);

  const makeAttempt = useCallback(
    (state) => ({
      ...state,
      attemptId: nextAttemptIdRef.current++,
    }),
    []
  );

  const recordOutcome = useCallback((targetGame, outcome, shouldSyncStats = true) => {
    if (recordedAttemptIdsRef.current.has(targetGame.attemptId)) return;
    recordedAttemptIdsRef.current.add(targetGame.attemptId);

    const isWin = outcome === 'win';
    const rem = targetGame.piles.reduce((sum, p) => sum + p.length, 0);
    const modeKey = targetGame.hardMode ? 'hard' : 'standard';
    const prev = statsByModeRef.current[modeKey];
    const next = {
      played: prev.played + 1,
      wins: prev.wins + (isWin ? 1 : 0),
      streak: isWin ? prev.streak + 1 : 0,
      maxStreak: isWin ? Math.max(prev.maxStreak, prev.streak + 1) : prev.maxStreak,
      bestLeft: prev.bestLeft === null ? rem : Math.min(prev.bestLeft, rem),
    };
    statsByModeRef.current[modeKey] = next;
    saveStats(targetGame.hardMode, next);

    if (shouldSyncStats) {
      setStats(next);
    }
  }, []);

  const abandonCurrentGameIfStarted = useCallback(
    (nextHard = game.hardMode) => {
      if (isWon || isLost || game.turn === 0) return;
      recordOutcome(game, 'loss', game.hardMode === nextHard);
    },
    [game, isWon, isLost, recordOutcome]
  );

  // Load matching stats whenever mode switches
  useEffect(() => {
    setStats(statsByModeRef.current[hardMode ? 'hard' : 'standard']);
  }, [hardMode]);

  // Keep latest game snapshot fresh for pagehide teardown
  useEffect(() => {
    latestGameRef.current = { game, isWon, isLost };
  }, [game, isWon, isLost]);

  // Keep today's date fresh if tab stays open past midnight
  useEffect(() => {
    const syncToday = () => {
      const current = getLocalDateKey();
      setTodayKey((prev) => (prev === current ? prev : current));
    };
    const intervalId = window.setInterval(syncToday, 60000);
    window.addEventListener('focus', syncToday);
    document.addEventListener('visibilitychange', syncToday);
    return () => {
      window.clearInterval(intervalId);
      window.removeEventListener('focus', syncToday);
      document.removeEventListener('visibilitychange', syncToday);
    };
  }, []);

  // Record finished deal outcome once per game attempt
  useEffect(() => {
    if (!isWon && !isLost) return;
    recordOutcome(game, isWon ? 'win' : 'loss', game.hardMode === hardMode);
  }, [isWon, isLost, game, hardMode, recordOutcome]);

  // Count half-played games as a loss on tab close or page refresh
  useEffect(() => {
    const onPageHide = (e) => {
      if (e.persisted) return;
      const { game: currentGame, isWon: won, isLost: lost } = latestGameRef.current;
      if (!won && !lost && currentGame.turn > 0) {
        recordOutcome(currentGame, 'loss', false);
      }
    };
    window.addEventListener('pagehide', onPageHide);
    return () => window.removeEventListener('pagehide', onPageHide);
  }, [recordOutcome]);

  // Persist solved daily deals separately per mode
  useEffect(() => {
    if (!isWon || game.dealType !== 'daily' || !game.dailyDateKey) return;
    const modeKey = game.hardMode ? 'hard' : 'standard';
    const dateKey = game.dailyDateKey;
    setSolvedDailies((prev) => {
      if (prev[modeKey].includes(dateKey)) return prev;
      const next = {
        ...prev,
        [modeKey]: [...prev[modeKey], dateKey].sort(),
      };
      saveSolvedDailies(next);
      return next;
    });
  }, [isWon, game.dealType, game.dailyDateKey, game.hardMode]);

  // Auto-clear transient status banner
  useEffect(() => {
    if (!statusToast) return;
    const id = window.setTimeout(() => setStatusToast(null), 3500);
    return () => window.clearTimeout(id);
  }, [statusToast]);

  // Auto-clear copied checkmark on the deal chip
  useEffect(() => {
    if (!copiedDealLabel) return;
    const id = window.setTimeout(() => setCopiedDealLabel(null), 1800);
    return () => window.clearTimeout(id);
  }, [copiedDealLabel]);

  // Auto-clear Check Winnability button result after 5 seconds
  useEffect(() => {
    if (!solverResult) return;
    const id = window.setTimeout(() => setSolverResult(null), 5000);
    return () => window.clearTimeout(id);
  }, [solverResult]);

  const resetTransient = useCallback(() => {
    setHoveredMoveId(null);
    setPileFilter(null);
    setSolverResult(null);
    setHintMoveId(null);
    setHintUnavailable(null);
    setCopiedDealLabel(null);
  }, []);

  const getOrSolveCurrentPosition = useCallback(() => {
    const key = getPositionKey(game.piles, game.wildCards.length, game.hardMode);
    if (solverCacheRef.current.key === key && solverCacheRef.current.result) {
      return solverCacheRef.current.result;
    }
    const res = solvePosition(game.piles, game.wildCards.length, game.hardMode, 200000);
    solverCacheRef.current = { key, result: res };
    return res;
  }, [game.piles, game.wildCards.length, game.hardMode]);

  const startNewDeal = useCallback(
    (nextHard = game.hardMode) => {
      abandonCurrentGameIfStarted(nextHard);
      resetTransient();
      setHardMode(nextHard);
      setGame(makeAttempt(createInitialState(randomSeed(), nextHard, 'random')));
    },
    [game.hardMode, abandonCurrentGameIfStarted, resetTransient, makeAttempt]
  );

  const startWinnableDeal = useCallback(
    (nextHard = game.hardMode) => {
      abandonCurrentGameIfStarted(nextHard);
      resetTransient();
      setHardMode(nextHard);
      const maxAttempts = nextHard ? 500 : 80;
      const nodeCap = nextHard ? 60000 : 80000;

      for (let attempt = 1; attempt <= maxAttempts; attempt++) {
        const seed = randomSeed();
        const candidate = createInitialState(seed, nextHard, 'winnable');
        if (enumerateMoves(candidate.piles, candidate.wildCards, nextHard).length === 0) continue;
        const result = solvePosition(candidate.piles, candidate.wildCards.length, nextHard, nodeCap);
        if (result.status === 'winnable') {
          solverCacheRef.current = {
            key: getPositionKey(candidate.piles, candidate.wildCards.length, nextHard),
            result,
          };
          setGame(
            makeAttempt({
              ...candidate,
              lastNotice: `Verified winnable deal found (${attempt} ${attempt === 1 ? 'try' : 'tries'}).`,
            })
          );
          setSolverResult({ status: 'winnable', nodes: result.nodes });
          return;
        }
      }

      setGame(makeAttempt(createInitialState(randomSeed(), nextHard, 'random')));
      setStatusToast(
        nextHard
          ? 'No winnable Hard Mode deal hit within 500 tries — dealt a random board.'
          : 'Dealt a fresh random board.'
      );
    },
    [game.hardMode, abandonCurrentGameIfStarted, resetTransient, makeAttempt]
  );

  const startDailyDeal = useCallback(
    (nextHard = game.hardMode, dateKeyOverride = null) => {
      abandonCurrentGameIfStarted(nextHard);
      resetTransient();
      setHardMode(nextHard);
      const currentToday = getLocalDateKey();
      setTodayKey(currentToday);
      const dateKey = dateKeyOverride || currentToday;
      const { candidate, result } = resolveDailyDeal(dateKey, nextHard);
      if (result) {
        solverCacheRef.current = {
          key: getPositionKey(candidate.piles, candidate.wildCards.length, nextHard),
          result,
        };
        setSolverResult({ status: 'winnable', nodes: result.nodes });
      }
      setGame(makeAttempt(candidate));
    },
    [game.hardMode, abandonCurrentGameIfStarted, resetTransient, makeAttempt]
  );

  const handleLoadDeal = useCallback(
    (parsed, targetHard) => {
      abandonCurrentGameIfStarted(targetHard);
      resetTransient();
      setHardMode(targetHard);
      setShowLoadModal(false);
      if (parsed.type === 'daily') {
        const { candidate, result } = resolveDailyDeal(parsed.dateKey, targetHard);
        if (result) {
          solverCacheRef.current = {
            key: getPositionKey(candidate.piles, candidate.wildCards.length, targetHard),
            result,
          };
          setSolverResult({ status: 'winnable', nodes: result.nodes });
        }
        setGame(makeAttempt(candidate));
        setStatusToast(
          `Loaded Daily ${parsed.dateKey}${targetHard ? ' (Hard Mode)' : ''}.`
        );
        return;
      }
      setGame(
        makeAttempt(createInitialState(parsed.seed, targetHard, 'custom', parsed.label, null))
      );
      setStatusToast(`Loaded deal ${parsed.label}${targetHard ? ' (Hard Mode)' : ''}.`);
    },
    [abandonCurrentGameIfStarted, resetTransient, makeAttempt]
  );

  const handleCopyDealCode = useCallback(async () => {
    const text = game.dealLabel;
    let ok = false;
    try {
      ok = await copyTextToClipboard(text);
    } catch {
      ok = false;
    }
    if (ok) {
      setCopiedDealLabel(text);
      setStatusToast(`Copied ${text} to clipboard.`);
    } else {
      setStatusToast(`Could not copy automatically — deal code is ${text}.`);
    }
  }, [game.dealLabel]);

  const restartCurrentDeal = useCallback(() => {
    abandonCurrentGameIfStarted(game.hardMode);
    resetTransient();
    setGame(
      makeAttempt(
        createInitialState(
          game.seed,
          game.hardMode,
          game.dealType,
          game.dealLabel,
          game.dailyDateKey
        )
      )
    );
  }, [game, abandonCurrentGameIfStarted, resetTransient, makeAttempt]);

  const handlePlayMove = useCallback(
    (move) => {
      resetTransient();
      setGame((prev) => applyMoveToState(prev, move));
    },
    [resetTransient]
  );

  const handleUndo = useCallback(() => {
    resetTransient();
    setGame((prev) => {
      if (prev.history.length === 0) return prev;
      const last = prev.history[prev.history.length - 1];
      return {
        ...prev,
        piles: last.piles,
        wildCards: last.wildCards,
        completedCards: last.completedCards,
        turn: last.turn,
        lastNotice: 'Undid last move.',
        history: prev.history.slice(0, -1),
      };
    });
  }, [resetTransient]);

  const handleToggleMode = useCallback(() => {
    const nextHard = !hardMode;
    if (game.dealType === 'daily') {
      const targetDateKey = game.dailyDateKey || getLocalDateKey();
      startDailyDeal(nextHard, targetDateKey);
      setStatusToast(
        nextHard
          ? `Hard Mode Daily ${targetDateKey}: 4s & 9s need 2 factors (1.44% winnable).`
          : `Returned to Standard Daily ${targetDateKey}.`
      );
      return;
    }
    startNewDeal(nextHard);
    setStatusToast(
      nextHard
        ? 'Hard Mode enabled: 4s & 9s need 2 factors (1.44% winnable).'
        : 'Returned to standard Factors rules.'
    );
  }, [hardMode, game.dealType, game.dailyDateKey, startDailyDeal, startNewDeal]);

  const handleCheckWinnability = useCallback(() => {
    if (isWon) {
      setSolverResult({ status: 'winnable', nodes: 0 });
      return;
    }
    if (isLost) {
      setSolverResult({ status: 'unwinnable', nodes: 0 });
      return;
    }
    const res = getOrSolveCurrentPosition();
    setSolverResult({ status: res.status, nodes: res.nodes });
  }, [isWon, isLost, getOrSolveCurrentPosition]);

  const handleHint = useCallback(() => {
    if (isWon || isLost) return;
    const res = getOrSolveCurrentPosition();
    if (res.status === 'winnable' && res.hintMove) {
      const matched = moves.find(
        (m) => m.pileMask === res.hintMove.pileMask && m.wildsUsed === res.hintMove.wildsUsed
      );
      if (matched) {
        setHintMoveId(matched.id);
        setHintUnavailable(null);
        if (pileFilter !== null && !matched.pileIndices.includes(pileFilter)) {
          setPileFilter(null);
        }
        return;
      }
    }
    setHintMoveId(null);
    setHintUnavailable(res.status);
    setStatusToast(
      res.status === 'unwinnable'
        ? 'No hint available — this position is unwinnable.'
        : 'Search limit reached — hint unavailable for this position.'
    );
  }, [isWon, isLost, getOrSolveCurrentPosition, moves, pileFilter]);

  const handlePileClick = (pileIndex) => {
    if (isWon || isLost) return;
    if (game.piles[pileIndex].length === 0) return;
    setPileFilter((prev) => (prev === pileIndex ? null : pileIndex));
  };

  // Keyboard shortcuts: 1-9 plays move, Z/U undoes, Escape closes modal / clears filter
  useEffect(() => {
    const onKeyDown = (e) => {
      if (e.ctrlKey || e.metaKey || e.altKey) return;
      if (e.key === 'Escape') {
        if (showLoadModal) setShowLoadModal(false);
        else if (showRules) setShowRules(false);
        else if (pileFilter !== null) setPileFilter(null);
        return;
      }
      if (showRules || showLoadModal) return;
      const tag = e.target && e.target.tagName ? e.target.tagName.toLowerCase() : '';
      if (tag === 'input' || tag === 'textarea' || tag === 'select') return;
      if ((e.key === 'z' || e.key === 'Z' || e.key === 'u' || e.key === 'U') && game.history.length > 0) {
        e.preventDefault();
        handleUndo();
        return;
      }
      if (e.key >= '1' && e.key <= '9') {
        const idx = Number(e.key) - 1;
        if (idx < filteredMoves.length) {
          e.preventDefault();
          handlePlayMove(filteredMoves[idx]);
        }
      }
    };
    window.addEventListener('keydown', onKeyDown);
    return () => window.removeEventListener('keydown', onKeyDown);
  }, [showRules, showLoadModal, pileFilter, filteredMoves, game.history.length, handlePlayMove, handleUndo]);

  const winPct = stats.played > 0 ? Math.round((stats.wins / stats.played) * 100) : 0;
  const completedCount = game.completedCards.length;
  const stackLayers = completedCount === 0 ? 0 : Math.min(6, Math.ceil(completedCount / 8));

  return (
    <div className="factors-app">
      {/* Top Header & Controls */}
      <header className="top-bar">
        <div className="brand">
          <div className="brand-title-row">
            <h1>FACTORS</h1>
            <button
              type="button"
              className={`deal-chip${isDealCopied ? ' is-copied' : ''}`}
              onClick={handleCopyDealCode}
              title={`Click to copy ${game.dealLabel} to clipboard`}
              aria-label={`Copy deal code ${game.dealLabel} to clipboard`}
            >
              <span>{game.dealLabel}</span>
              {isDealCopied ? <IconCheck /> : <IconCopy />}
            </button>
            {game.hardMode && (
              <span className="hard-chip" title="4s and 9s require two factors (1.44% winnable over 1M games)">
                HARD MODE · 1.44%
              </span>
            )}
          </div>
          <p className="brand-sub">52-Card Open-Information Factor Solitaire</p>
        </div>

        <div className="toolbar">
          <button
            className={`btn btn--toggle${hardMode ? ' btn--hard' : ''}`}
            onClick={handleToggleMode}
            title="Toggle optional Hard Mode (4s and 9s need 2 factors)"
          >
            {hardMode ? 'Hard Mode: ON' : 'Hard Mode'}
          </button>
          <button className="btn btn--primary" onClick={() => startNewDeal()}>
            <IconShuffle />
            <span>New Deal</span>
          </button>
          <button className="btn" onClick={() => startWinnableDeal()}>
            <IconSparkle />
            <span>Winnable</span>
          </button>
          <button
            className={`btn${isDailyMode ? ' btn--daily-active' : ''}${isTodayDailySolved ? ' btn--daily-solved' : ''}`}
            onClick={() => startDailyDeal()}
            aria-pressed={isDailyMode}
            title={
              isTodayDailySolved
                ? `Today's ${hardMode ? 'Hard Mode ' : ''}Daily deal solved! Click to replay.`
                : isDailyMode && game.dailyDateKey && game.dailyDateKey !== todayKey
                  ? `Daily mode active (${game.dailyDateKey}). Click to switch to today's ${hardMode ? 'Hard Mode ' : ''}Daily deal.`
                  : isDailyMode
                    ? `Daily mode active (${game.dailyDateKey || todayKey}). Click to restart today's ${hardMode ? 'Hard Mode ' : ''}Daily deal.`
                    : `Play today's ${hardMode ? 'Hard Mode ' : ''}Daily deal`
            }
          >
            {isTodayDailySolved ? <IconCheck /> : <IconCalendar />}
            <span>Daily</span>
          </button>
          <button
            className="btn"
            onClick={() => setShowLoadModal(true)}
            title="Load a specific deal code or daily date"
          >
            <IconLoad />
            <span>Load</span>
          </button>
          <button
            className="btn"
            onClick={handleUndo}
            disabled={game.history.length === 0}
            title="Undo last move (Z)"
          >
            <IconUndo />
            <span>Undo</span>
          </button>
          <button className="btn" onClick={restartCurrentDeal} title="Restart this exact deal">
            <IconRestart />
            <span>Restart</span>
          </button>
          <button className="btn" onClick={() => setShowRules(true)}>
            <IconHelp />
            <span>Rules</span>
          </button>
        </div>
      </header>

      {statusToast && <div className="toast-banner">{statusToast}</div>}

      {/* Main Split Workspace: Felt Tabletop (Left) + Moves Sidebar (Right) */}
      <main className="workspace">
        {/* LEFT: Emerald Felt Tabletop */}
        <section className="felt-table" aria-label="Factors game board">
          {/* Reserves Row: Stacked Wild Reserve + Face-Down Completed Pile */}
          <div className="reserves-row">
            {/* Wild Reserve (Slightly Stacked) */}
            <div className="reserve-zone reserve-zone--wild">
              <div className="reserve-header">
                <span className="reserve-title">WILD RESERVE</span>
                <span className="reserve-badge">{game.wildCards.length}</span>
                <span className="reserve-meta">A, J, Q, K · auto-collected</span>
              </div>
              <div className="wild-stack">
                {game.wildCards.length === 0 ? (
                  <div className="empty-slot empty-slot--wild">Empty</div>
                ) : (
                  game.wildCards.map((card, idx) => {
                    const willUse = activeMove ? idx < activeMove.wildsUsed : false;
                    const red = isRedSuit(card.suit);
                    return (
                      <div
                        key={card.id}
                        className={`wild-card${red ? ' is-red' : ' is-black'}${willUse ? ' is-active-wild' : ''}`}
                        style={{ zIndex: idx + 1 }}
                        title={`${card.char} of ${SUIT_NAME[card.suit]} (Wild)`}
                      >
                        <div className="wild-card__corner">
                          <span className="wild-card__rank">{card.char}</span>
                          <span className="wild-card__suit">{SUIT_SYMBOL[card.suit]}</span>
                        </div>
                        <div className="wild-card__center">{SUIT_SYMBOL[card.suit]}</div>
                        {willUse && <span className="mini-tag mini-tag--play">USE</span>}
                      </div>
                    );
                  })
                )}
              </div>
            </div>

            {/* Completed / Discard Pile (Face-Down with Live Count on Top) */}
            <div className="reserve-zone reserve-zone--completed">
              <div className="reserve-header">
                <span className="reserve-title reserve-title--blue">COMPLETED</span>
                <span className="reserve-meta">Face-down</span>
              </div>
              <div className="completed-stack-wrap" title={`${completedCount} cards completed (cleared moves + auto-cleared 7s)`}>
                {completedCount === 0 ? (
                  <div className="empty-slot empty-slot--completed">
                    <span className="completed-count-zero">0</span>
                    <span className="completed-sub">cards</span>
                  </div>
                ) : (
                  <div className="completed-deck">
                    {Array.from({ length: stackLayers }).map((_, layerIdx) => {
                      const offset = (stackLayers - 1 - layerIdx) * 2.5;
                      const isTop = layerIdx === stackLayers - 1;
                      return (
                        <div
                          key={layerIdx}
                          className={`card-back${isTop ? ' card-back--top' : ''}`}
                          style={{
                            transform: `translate(${offset}px, ${-offset}px)`,
                            zIndex: layerIdx + 1,
                          }}
                        >
                          {isTop && (
                            <div className="completed-count-badge">
                              <span className="completed-count-num">{completedCount}</span>
                              <span className="completed-count-lbl">
                                {completedCount === 1 ? 'card' : 'cards'}
                              </span>
                            </div>
                          )}
                        </div>
                      );
                    })}
                  </div>
                )}
              </div>
            </div>
          </div>

          <div className="table-divider" />

          {/* Four Visible Cascading Piles */}
          <div className="piles-area">
            <div className="direction-rail" aria-hidden="true">
              <span className="direction-rail__label">BACK</span>
              <span className="direction-rail__line" />
              <span className="direction-rail__arrow">▼</span>
            </div>

            <div className="piles-grid">
              {game.piles.map((pile, pIdx) => {
                // Display back-to-front so playable front card sits at the bottom
                const displayCards = pile.slice().reverse();
                const isPileTargeted = activeMove ? activeMove.pileIndices.includes(pIdx) : false;
                const isFiltered = pileFilter === pIdx;

                return (
                  <div key={pIdx} className={`pile-col${isFiltered ? ' is-filtered' : ''}`}>
                    <div className="pile-header">
                      <span className="pile-name">PILE {pIdx + 1}</span>
                      <span className="pile-len">
                        {pile.length} {pile.length === 1 ? 'card' : 'cards'}
                      </span>
                    </div>

                    {pile.length === 0 ? (
                      <div className="pile-cleared">
                        <span className="pile-cleared__check">✓</span>
                        <span>Cleared</span>
                      </div>
                    ) : (
                      <>
                        <div className="pile-cascade">
                          {displayCards.map((card, visualIdx) => {
                            const isFront = visualIdx === displayCards.length - 1;
                            const isNext = visualIdx === displayCards.length - 2;
                            const isWild = isWildRank(card.rank);
                            const isSeven = card.rank === 7;
                            const red = isRedSuit(card.suit);
                            const highlighted = isFront && isPileTargeted;
                            const revealNext = isNext && isPileTargeted;

                            const roleClass = isWild
                              ? ' card-role--wild'
                              : isSeven
                                ? ' card-role--seven'
                                : '';

                            return (
                              <div
                                key={card.id}
                                className={[
                                  'pile-card',
                                  isFront ? 'pile-card--front' : 'pile-card--strip',
                                  red ? 'is-red' : 'is-black',
                                  roleClass,
                                  highlighted ? 'is-play-target' : '',
                                  revealNext ? 'is-next-reveal' : '',
                                  isFront && isFiltered ? 'is-filter-selected' : '',
                                ]
                                  .filter(Boolean)
                                  .join(' ')}
                                style={{ zIndex: visualIdx + 1 }}
                                onClick={isFront ? () => handlePileClick(pIdx) : undefined}
                                title={
                                  isFront
                                    ? `${card.char} of ${SUIT_NAME[card.suit]} — Click to filter moves using Pile ${pIdx + 1}`
                                    : `${card.char} of ${SUIT_NAME[card.suit]}`
                                }
                              >
                                <div className="pile-card__top">
                                  <span className="pile-card__corner">
                                    {card.char}
                                    {SUIT_SYMBOL[card.suit]}
                                  </span>
                                  {isWild ? (
                                    <span className="role-pill role-pill--wild">W</span>
                                  ) : isSeven ? (
                                    <span className="role-pill role-pill--seven">AUTO</span>
                                  ) : (
                                    <span className="pile-card__corner-right">
                                      {card.char}
                                      {SUIT_SYMBOL[card.suit]}
                                    </span>
                                  )}
                                </div>

                                {isFront && (
                                  <>
                                    <div className="pile-card__center">
                                      {card.char}
                                      {SUIT_SYMBOL[card.suit]}
                                    </div>
                                    <div className="pile-card__bottom">
                                      {highlighted && (
                                        <span className="mini-tag mini-tag--play">PLAY</span>
                                      )}
                                      <span className="pile-card__corner-br">
                                        {card.char}
                                        {SUIT_SYMBOL[card.suit]}
                                      </span>
                                    </div>
                                  </>
                                )}
                              </div>
                            );
                          })}
                        </div>

                        <button
                          type="button"
                          className={`front-badge${isFiltered ? ' is-active' : ''}`}
                          onClick={() => handlePileClick(pIdx)}
                        >
                          {isFiltered ? 'FILTERED P' + (pIdx + 1) : '▲ FRONT'}
                        </button>
                      </>
                    )}
                  </div>
                );
              })}
            </div>
          </div>

          {/* Last Action / Sweep Feed */}
          <div className="table-footer">
            <span className="table-notice">{game.lastNotice}</span>
            <span className="table-legend">
              <span className="legend-dot legend-dot--wild">W</span> Wild (A/J/Q/K)
              <span className="legend-sep">•</span>
              <span className="legend-dot legend-dot--seven">7</span> Auto-Clear
            </span>
          </div>
        </section>

        {/* RIGHT: Interactive Sidebar & Moves List */}
        <aside className="sidebar" aria-label="Game status and available moves">
          {/* Telemetry Strip */}
          <div className="metrics-row">
            <div className="metric-box">
              <span className="metric-val">{remainingCards}</span>
              <span className="metric-lbl">Left</span>
            </div>
            <div className="metric-box">
              <span className="metric-val">{game.turn}</span>
              <span className="metric-lbl">Moves</span>
            </div>
            <div
              className={`metric-box${
                helperSurplus < 0
                  ? ' metric-box--danger'
                  : helperSurplus === 0
                    ? ' metric-box--warn'
                    : ' metric-box--good'
              }`}
              title="Helper surplus: starts at +4 (or 0 in Hard Mode). Below 0 means a win is mathematically impossible."
            >
              <span className="metric-val">
                {helperSurplus > 0 ? `+${helperSurplus}` : helperSurplus}
              </span>
              <span className="metric-lbl">Surplus</span>
            </div>
          </div>

          {/* Solver Row: Check Winnability (Left) + Hint (Right) */}
          <div className="solver-row">
            <button
              type="button"
              className={`btn btn--solver${solverResult ? ` btn--solver-${solverResult.status}` : ''}`}
              onClick={handleCheckWinnability}
              title={
                solverResult
                  ? `Searched ${solverResult.nodes.toLocaleString()} states — click to re-check`
                  : 'Check whether this position is still winnable'
              }
            >
              {!solverResult && <IconSearch />}
              <span>
                {!solverResult
                  ? 'Check Winnability'
                  : solverResult.status === 'winnable'
                    ? 'Winnable ✓'
                    : solverResult.status === 'unwinnable'
                      ? 'Unwinnable ✕'
                      : 'Inconclusive'}
              </span>
            </button>

            <button
              type="button"
              className={`btn btn--hint${
                hintMoveId
                  ? ' btn--hint-active'
                  : hintUnavailable
                    ? ` btn--hint-${hintUnavailable}`
                    : ''
              }`}
              onClick={handleHint}
              disabled={isWon || isLost}
              title={
                hintMoveId
                  ? 'Winning first move highlighted below'
                  : hintUnavailable === 'unwinnable'
                    ? 'No winning move found from this position'
                    : hintUnavailable === 'inconclusive'
                      ? 'Search limit reached — hint unavailable'
                      : 'Highlight a winning next move'
              }
            >
              <IconLightbulb />
              <span>
                {hintMoveId ? 'Hint Shown' : hintUnavailable ? 'No Hint' : 'Hint'}
              </span>
            </button>
          </div>

          {/* Available Moves List */}
          <div className="moves-panel">
            <div className="moves-panel__header">
              <div className="moves-title-wrap">
                <h2>Available Moves</h2>
                <span className="moves-count">{filteredMoves.length}</span>
              </div>
              {pileFilter !== null ? (
                <button className="clear-filter-btn" onClick={() => setPileFilter(null)}>
                  Clear P{pileFilter + 1} ✕
                </button>
              ) : (
                <span className="keys-hint">Keys 1–9</span>
              )}
            </div>

            {isWon ? (
              <div className="outcome-card outcome-card--win">
                <div className="outcome-title">You Won!</div>
                <p>
                  Cleared all 4 piles in <strong>{game.turn} moves</strong> with{' '}
                  <strong>{game.wildCards.length}</strong> unused{' '}
                  {game.wildCards.length === 1 ? 'wild' : 'wilds'}.
                </p>
                <div className="outcome-actions">
                  <button className="btn btn--primary" onClick={() => startNewDeal()}>
                    New Deal
                  </button>
                  <button className="btn" onClick={restartCurrentDeal}>
                    Replay
                  </button>
                </div>
              </div>
            ) : isLost ? (
              <div className="outcome-card outcome-card--loss">
                <div className="outcome-title">No Moves Left</div>
                <p>
                  <strong>{remainingCards}</strong>{' '}
                  {remainingCards === 1 ? 'card remains' : 'cards remain'} trapped in the piles.
                </p>
                <div className="outcome-actions">
                  {game.history.length > 0 && (
                    <button className="btn btn--primary" onClick={handleUndo}>
                      Undo Last
                    </button>
                  )}
                  <button className="btn" onClick={restartCurrentDeal}>
                    Restart
                  </button>
                  <button className="btn" onClick={() => startNewDeal()}>
                    New Deal
                  </button>
                </div>
              </div>
            ) : (
              <div className="moves-list" onMouseLeave={() => setHoveredMoveId(null)}>
                {filteredMoves.map((move, idx) => {
                  const isHint = hintMoveId === move.id;

                  return (
                    <button
                      key={`${game.seed}-${game.turn}-${move.id}-${move.cards.map((c) => c.id).join('')}`}
                      type="button"
                      className={`move-item${isHint ? ' is-hint' : ''}`}
                      onPointerEnter={(e) => {
                        if (e.pointerType === 'mouse') setHoveredMoveId(move.id);
                      }}
                      onPointerLeave={(e) => {
                        if (e.pointerType === 'mouse') setHoveredMoveId(null);
                      }}
                      onFocus={(e) => {
                        try {
                          if (e.currentTarget.matches(':focus-visible')) {
                            setHoveredMoveId(move.id);
                          }
                        } catch {
                          // Ignore selector errors on older browsers
                        }
                      }}
                      onBlur={() => setHoveredMoveId(null)}
                      onClick={(e) => {
                        e.currentTarget.blur();
                        handlePlayMove(move);
                      }}
                    >
                      <span className="move-num">{idx < 9 ? idx + 1 : '·'}</span>
                      <div className="move-main">
                        <div className="move-cards">
                          {move.cards.map((c, ci) => (
                            <React.Fragment key={c.id}>
                              {ci > 0 && <span className="move-plus">+</span>}
                              <span className={`move-pill${isRedSuit(c.suit) ? ' is-red' : ''}`}>
                                <span className="move-pill__rank">{c.char}</span>
                                <span className="move-pill__suit">{SUIT_SYMBOL[c.suit]}</span>
                              </span>
                            </React.Fragment>
                          ))}
                          {move.wildCardsUsed.map((wc) => (
                            <React.Fragment key={wc.id}>
                              <span className="move-plus">+</span>
                              <span
                                className={`move-pill move-pill--wild${isRedSuit(wc.suit) ? ' is-red' : ''}`}
                              >
                                <span className="move-pill__rank">{wc.char}</span>
                                <span className="move-pill__suit">{SUIT_SYMBOL[wc.suit]}</span>
                              </span>
                            </React.Fragment>
                          ))}
                        </div>
                      </div>
                      <div className="move-aside">
                        {isHint && <span className="hint-chip">HINT</span>}
                        <span
                          className={`move-tag move-tag--${move.tag.toLowerCase().replace(/[^a-z0-9]/g, '-')}`}
                        >
                          {move.tag}
                        </span>
                      </div>
                    </button>
                  );
                })}
              </div>
            )}
          </div>

          {/* Local Stats Panel */}
          <div className="stats-card">
            <div className="stats-title">
              {game.hardMode ? 'Hard Mode Stats' : 'Session Stats'}
            </div>
            <div className="stats-grid">
              <div>
                <span className="stat-v">{stats.played}</span>
                <span className="stat-k">Played</span>
              </div>
              <div>
                <span className="stat-v">{winPct}%</span>
                <span className="stat-k">Win Rate</span>
              </div>
              <div>
                <span className="stat-v">{stats.streak}</span>
                <span className="stat-k">Streak</span>
              </div>
              <div>
                <span className="stat-v">{stats.bestLeft === null ? '—' : stats.bestLeft}</span>
                <span className="stat-k">Best Left</span>
              </div>
            </div>
          </div>
        </aside>
      </main>

      {showLoadModal && (
        <LoadDealModal
          currentHardMode={hardMode}
          onLoad={handleLoadDeal}
          onClose={() => setShowLoadModal(false)}
        />
      )}

      {showRules && <RulesModal hardMode={game.hardMode} onClose={() => setShowRules(false)} />}
    </div>
  );
}