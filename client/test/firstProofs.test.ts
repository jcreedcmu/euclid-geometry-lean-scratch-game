import * as fs from 'node:fs';
import * as path from 'node:path';
import { spawnSync } from 'node:child_process';
import * as Blockly from 'blockly';
import { defineBlocks } from '../src/blocks';
import { workspaceToLean } from '../src/workspaceToLean';

const levels = Array.from({ length: 10 }, (_, i) => i + 1);
const solution = (n: number) => JSON.parse(fs.readFileSync(
  path.resolve(`EuclidGame/solutions/FirstProofs__${n}.json`), 'utf8'));

describe('First Proofs saved solutions', () => {
  beforeAll(() => defineBlocks());

  test.each(levels)('level %i survives Blockly serialization', n => {
    const state = solution(n);
    const proof = state.blocks.blocks[0].inputs.LEMMA_PROOF.block;
    const workspace = new Blockly.Workspace();
    try {
      Blockly.serialization.workspaces.load({ blocks: { languageVersion: 0, blocks: [proof] } }, workspace);
      const reloaded = Blockly.serialization.workspaces.save(workspace);
      // Missing mutator state can silently drop witness names or arguments.
      // Compare generated proof text before and after loading in real Blockly.
      expect(workspaceToLean(reloaded).leanCode).toBe(workspaceToLean({
        blocks: { languageVersion: 0, blocks: [proof] },
      }).leanCode);
      expect(workspace.getAllBlocks(false).some(b => b.type === 'tactic_other')).toBe(false);
    } finally {
      workspace.dispose();
    }
  });

  test('the arithmetic lesson retains an explicit final reflexivity step', () => {
    expect(workspaceToLean(solution(2)).leanCode).toMatch(/ring_step\s+rfl/);
  });

  test('committed browser metadata matches the saved solution statements', () => {
    const metadata = JSON.parse(fs.readFileSync('client/src/levels/FirstProofs/levels.json', 'utf8'));
    expect(metadata).toHaveLength(10);
    for (const level of metadata) {
      expect(solution(level.index).blocks.blocks[0].fields.THEOREM_DECLARATION)
        .toBe(level.theoremStatement);
    }
  });

  // Run after `cd Projects/MathlibDemo && lake build MathlibDemo.Preamble`:
  // CHECK_LEAN_SOLUTIONS=1 npm run test:unit -- --runInBand firstProofs
  const leanTest = process.env.CHECK_LEAN_SOLUTIONS === '1' ? test : test.skip;
  leanTest('all generated solutions are checked by the live-session Lean environment', () => {
    const source = [
      'import MathlibDemo.Preamble',
      'open EuclidArithmetic',
      'set_option linter.unusedTactic false',
      ...levels.map(n => workspaceToLean(solution(n)).leanCode),
      // Check the intermediate state: normalization must not finish the goal.
      'example : (2 : ℤ) * 3 = 6 := by',
      '  ring_step',
      '  guard_target = (6 : ℤ) = 6',
      '  rfl',
    ].join('\n');
    const result = spawnSync('lake', ['env', 'lean', '--stdin'], {
      cwd: path.resolve('Projects/MathlibDemo'), input: source, encoding: 'utf8', timeout: 120000,
    });
    if (result.error) throw result.error;
    if (result.status !== 0) throw new Error(result.stdout + result.stderr);
    expect(result.status).toBe(0);
  }, 130000);
});
