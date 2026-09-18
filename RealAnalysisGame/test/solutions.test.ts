/**
 * Block-proof transcription check (phase Transcription; see BLOCKS_PORT.md).
 *
 * For each authored solution under `RealAnalysisGame/solutions/<World>/<key>.json`,
 * assert that `workspaceToLean`'s emitted proof body equals the level's reference
 * proof — the "ledger" (`RealAnalysisGame/test/ledger.json`, from
 * `scripts/extract-ledger.mjs`) — compared whitespace-leniently.
 *
 * Since every reference proof already elaborates (green-state milestone), a
 * textual match means the block proof elaborates too, with no Lean at test time.
 * The suite gates on exact (whitespace-lenient) matches and on full coverage
 * (every ledger level has a solution); jest reports any mismatch's ref/got diff.
 *
 * This check is scoped to the game content and its fixtures live here; its only
 * cross-boundary dependency is the client's blocks→Lean codegen (`workspaceToLean`).
 */
import { readFileSync, readdirSync, existsSync } from 'fs';
import { join } from 'path';
import { workspaceToLean } from '../../client/src/workspaceToLean';
import type { BlocklyState } from '../../client/src/Blockly';

const LEDGER = JSON.parse(
  readFileSync('RealAnalysisGame/test/ledger.json', 'utf8'),
) as Record<string, string>;
const SOLUTIONS_DIR = 'RealAnalysisGame/solutions';

/** Collapse whitespace so the comparison ignores indentation and line breaks. */
const norm = (s: string): string => s.replace(/\s+/g, ' ').trim();

/** The block generator uses the game's explicit, order-insensitive `use_only`.
 * Reference proofs predate that pedagogical spelling and the geometry-aware
 * apply wrapper. The wrapper tries ordinary apply first (unchanged for these
 * analysis proofs); compare their underlying tactic transcripts. */
const normForLedger = (s: string): string =>
  norm(s).replace(/\buse_only\b/g, 'use').replace(/\bgeometry_apply\b/g, 'apply');

/** Proof body = everything after the lemma's first `:= by`, with the synthetic
 * trailing `skip` marker-anchor (added by the lemma codegen, not a real tactic)
 * dropped. */
function proofBody(lean: string): string {
  const i = lean.indexOf(':= by');
  const body = i < 0 ? lean : lean.slice(i + ':= by'.length);
  return norm(body).replace(/\s*\bskip$/, '');
}

function findSolutions(dir: string): string[] {
  if (!existsSync(dir)) return [];
  const out: string[] = [];
  for (const ent of readdirSync(dir, { withFileTypes: true })) {
    const p = join(dir, ent.name);
    if (ent.isDirectory()) out.push(...findSolutions(p));
    else if (ent.name.endsWith('.json')) out.push(p);
  }
  return out;
}

const keyOf = (file: string) => file.replace(/.*[\\/]/, '').replace(/\.json$/, '');
const solutions = findSolutions(SOLUTIONS_DIR).sort();

describe('block solutions match their reference proofs', () => {
  test('the ledger exists and is non-empty', () => {
    expect(Object.keys(LEDGER).length).toBeGreaterThan(0);
  });

  test('every ledger level has a solution', () => {
    const covered = new Set(solutions.map(keyOf));
    const missing = Object.keys(LEDGER).filter((k) => !covered.has(k)).sort();
    expect(missing).toEqual([]);
  });

  for (const file of solutions) {
    const key = keyOf(file);
    test(key, () => {
      expect(LEDGER[key]).toBeDefined();
      const state = JSON.parse(readFileSync(file, 'utf8')) as BlocklyState;
      const got = proofBody(workspaceToLean(state).leanCode);
      expect(normForLedger(got)).toBe(normForLedger(LEDGER[key] ?? ''));
    });
  }
});
