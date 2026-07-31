#!/usr/bin/env node
/**
 * Build the reference-proof "ledger": for each level, the tactic body of its
 * `Statement` reference proof, with `Hint`/`Branch`/`AllowBlock` macros and
 * comments stripped (they have no block-codegen counterpart). The golden diff
 * test (RealAnalysisGame/test/solutions.test.ts) compares this — whitespace-leniently —
 * against `workspaceToLean(solution)` for each authored block proof.
 *
 * Source of truth: the checked-in `.lean` level files (which the green-state
 * milestone already proved elaborate). Output: RealAnalysisGame/test/ledger.json, keyed
 * `"<World>__<level>"` to match the emitted `level__<World>__<N>.json`.
 *
 * Run: node scripts/extract-ledger.mjs
 */
import { readFileSync, writeFileSync, readdirSync, statSync } from 'node:fs';
import { join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = join(dirname(fileURLToPath(import.meta.url)), '..');
const LEVELS = join(ROOT, 'RealAnalysisGame/Game/Levels');
const OUT = join(ROOT, 'RealAnalysisGame/test/ledger.json');

// Commands that end a proof body when they appear at column 0. Includes `end`
// (namespace close) and a following `lemma`/`theorem`/`Statement` — some levels
// state the exercise as a `lemma`, and a file may hold a helper before/after.
const STOP = /^(Conclusion|NewTactic|NewTheorem|NewDefinition|TheoremDoc|DefinitionDoc|TacticDoc|Introduction|Image|Statement|lemma|theorem|end|LemmaTab|AllowBlock|OnlyPoints|DisabledTactic|LemmaDoc)\b/;

function walk(dir) {
  const out = [];
  for (const name of readdirSync(dir)) {
    const p = join(dir, name);
    if (statSync(p).isDirectory()) out.push(...walk(p));
    else if (name.endsWith('.lean')) out.push(p);
  }
  return out;
}

/** Strip `Hint (...)` / `Branch` blocks, line and block comments, and blanks. */
function stripAnnotations(lines) {
  const out = [];
  let inHint = false;
  for (let ln of lines) {
    const s = ln.trim();
    if (!inHint && /^(Hint|Branch)\b/.test(s)) {
      // A Hint/Branch may carry a multi-line string arg; it continues while the
      // running quote count on the opening line is odd.
      inHint = (ln.split('"').length - 1) % 2 === 1;
      continue;
    }
    if (inHint) {
      inHint = !((ln.split('"').length - 1) % 2 === 1);
      continue;
    }
    ln = ln.replace(/--.*$/, '');           // line comment
    if (ln.trim()) out.push(ln);
  }
  return out.join('\n').replace(/\/-[\s\S]*?-\//g, '').split('\n').filter((l) => l.trim());
}

const ledger = {};
let count = 0;
for (const file of walk(LEVELS)) {
  const text = readFileSync(file, 'utf8');
  const lines = text.split('\n');
  let world = null, level = null, i = 0;
  while (i < lines.length) {
    const line = lines[i];
    const mw = line.match(/^World "([^"]+)"/);
    if (mw) world = mw[1];
    const ml = line.match(/^Level (\d+)/);
    if (ml) level = ml[1];
    if (/^(Statement|lemma|theorem)\b/.test(line)) {
      // find `:= by` (possibly several lines down for a multi-line signature)
      let j = i;
      while (j < lines.length && !/:=\s*by\b/.test(lines[j])) j++;
      const body = [];
      // content after `by` on the same line, if any
      const after = (lines[j] ?? '').replace(/^.*:=\s*by\b/, '');
      if (after.trim()) body.push(after);
      j++;
      for (; j < lines.length; j++) {
        if (STOP.test(lines[j])) break;
        body.push(lines[j]);
      }
      if (world && level) {
        ledger[`${world}__${level}`] = stripAnnotations(body).join('\n');
        count++;
      }
      i = j;
      continue;
    }
    i++;
  }
}

writeFileSync(OUT, JSON.stringify(ledger, null, 2) + '\n');
console.log(`Wrote ${count} proofs to ${OUT}`);
