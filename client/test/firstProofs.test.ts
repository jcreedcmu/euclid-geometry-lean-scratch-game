import * as fs from 'node:fs';
import * as path from 'node:path';
import { spawnSync } from 'node:child_process';
import * as Blockly from 'blockly';
import { defineBlocks } from '../src/blocks';
import { workspaceToLean } from '../src/workspaceToLean';
import { DEFAULT_PRELUDE } from '../src/LevelEvaluator';

const worlds = [{ id: 'FirstProofs', count: 12 }, { id: 'ParityPractice', count: 12 }];
const levels = worlds.flatMap(world => Array.from({ length: world.count }, (_, i) => ({
  worldId: world.id, index: i + 1,
})));
const solution = (worldId: string, n: number) => JSON.parse(fs.readFileSync(
  path.resolve(`EuclidGame/solutions/${worldId}__${n}.json`), 'utf8'));

describe('integer world saved solutions', () => {
  beforeAll(() => defineBlocks());

  test.each(levels)('$worldId level $index survives Blockly serialization', ({ worldId, index }) => {
    const state = solution(worldId, index);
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

  test('the arithmetic lesson records a calculation and applies it', () => {
    expect(workspaceToLean(solution('FirstProofs', 3)).leanCode).toMatch(/have h := \(calc[\s\S]*apply h/);
  });

  test('the opening boss combines fix, assume, unfold at, choose, use, and calc', () => {
    const code = workspaceToLean(solution('FirstProofs', 12)).leanCode;
    expect(code).toMatch(/intro n[\s\S]*intro h[\s\S]*unfold IsEven at h[\s\S]*choose k hk using h[\s\S]*unfold IsOdd[\s\S]*use_only k - 1[\s\S]*calc/);
  });

  test('Parity World introduces Have at level 8 and uses curated theorem cards', () => {
    const code = workspaceToLean(solution('ParityPractice', 8)).leanCode;
    expect(code).toContain('have hMN : IsEven (m + n) := by');
    expect(code).toContain('EuclidArithmetic.OddPlusOdd');
    expect(code).toContain('EuclidArithmetic.OddPlusEven');
  });

  test('EvensSum card generates the selected Lean theorem', () => {
    const code = workspaceToLean({
      blocks: { languageVersion: 0, blocks: [{
        type: 'lemma',
        fields: {
          THEOREM_NAME: 'evens_sum_card_check',
          THEOREM_DECLARATION: '(m n : ℤ) (hm : IsEven m) (hn : IsEven n) : IsEven (m + n)',
        },
        inputs: { LEMMA_PROOF: { block: {
          type: 'tactic_apply',
          inputs: { ARG: { block: { type: 'term_evens_sum' } } },
        } } },
      }] },
    }).leanCode;
    expect(code).toContain('geometry_apply EuclidArithmetic.EvensSum');
  });

  test('neither opening world needs a Rewrite block', () => {
    for (const { worldId, index } of levels) {
      const blocks = JSON.stringify(solution(worldId, index));
      expect(blocks).not.toMatch(/"type":"tactic_rewrite(?:_at)?"/);
    }
  });

  test('committed browser metadata matches the saved solution statements', () => {
    for (const world of worlds) {
      const metadata = JSON.parse(fs.readFileSync(`client/src/levels/${world.id}/levels.json`, 'utf8'));
      expect(metadata).toHaveLength(world.count);
      for (const level of metadata) {
        expect(solution(world.id, level.index).blocks.blocks[0].fields.THEOREM_DECLARATION)
          .toBe(level.theoremStatement);
      }
    }
  });

  // Run after `cd Projects/MathlibDemo && lake build MathlibDemo.Preamble`:
  // CHECK_LEAN_SOLUTIONS=1 npm run test:unit -- --runInBand firstProofs
  const leanTest = process.env.CHECK_LEAN_SOLUTIONS === '1' ? test : test.skip;
  leanTest('all generated solutions are checked by the live-session Lean environment', () => {
    const source = [
      DEFAULT_PRELUDE,
      ...levels.map(({ worldId, index }) => workspaceToLean(solution(worldId, index)).leanCode),
    ].join('\n');
    const result = spawnSync('lake', ['env', 'lean', '--stdin'], {
      cwd: path.resolve('Projects/MathlibDemo'), input: source, encoding: 'utf8', timeout: 120000,
    });
    if (result.error) throw result.error;
    if (result.status !== 0) throw new Error(result.stdout + result.stderr);
    expect(result.status).toBe(0);
  }, 130000);
});
