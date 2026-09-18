import * as Blockly from 'blockly';
import { defineBlocks } from '../src/blocks';
import { migrateCalcInputs } from '../src/calcMigration';
import { workspaceToLean, type SerializedWorkspace } from '../src/workspaceToLean';

const prop = (name: string) => ({ block: { type: 'prop', fields: { PROP_NAME: name } } });
const dist = (a: string, b: string) => ({ block: { type: 'euclid_distance', inputs: { POINT1: prop(a), POINT2: prop(b) } } });
const code = (state: SerializedWorkspace) => workspaceToLean({ blocks: { blocks: [{
  type: 'lemma', fields: { THEOREM_NAME: 'test', THEOREM_DECLARATION: ': True' },
  inputs: { LEMMA_PROOF: { block: state.blocks?.blocks?.[0] } },
}] } }).leanCode;

describe('calc expression sockets', () => {
  beforeAll(() => defineBlocks());
  test('positive distance contains a draggable distance and preserves legacy endpoints', () => {
    const old = { type: 'euclid_dist_pos', fields: { FACT: 'hpos' },
      inputs: { POINT1: prop('Q'), POINT2: prop('P'), NE: prop('hPQ') } };
    const migrated = migrateCalcInputs(old);
    expect(migrateCalcInputs(migrated)).toEqual(migrated);
    expect(old.inputs.POINT1).toEqual(prop('Q'));
    const ws = new Blockly.Workspace();
    const positive = Blockly.serialization.blocks.append(migrated, ws);
    expect(positive.getInput('POINT1')).toBeNull();
    const distance = positive.getInputTargetBlock('DISTANCE');
    expect(distance?.type).toBe('euclid_distance');
    expect(distance?.getInputTargetBlock('POINT1')?.getFieldValue('PROP_NAME')).toBe('Q');
    expect(distance?.getInputTargetBlock('POINT2')?.getFieldValue('PROP_NAME')).toBe('P');
    const saved = Blockly.serialization.workspaces.save(ws);
    expect(code(saved)).toContain('have hpos : 0 < distance {Q, P}ᵤ := by\n    apply dist_pos_of_ne\n    first | apply (hPQ) | apply Ne.symm (hPQ)');
    Blockly.serialization.workspaces.load(saved, ws);
    expect(code(Blockly.serialization.workspaces.save(ws))).toBe(code(saved));
    ws.dispose();
  });
  test('a single calc row is parenthesized too', () => {
    const result = code({ blocks: { blocks: [{ type: 'tactic_calc',
      fields: { NAME: 'h', REL_0: 'EQ' },
      inputs: { LHS: dist('A', 'A'), RHS_0: { block: { type: 'term_zero' } }, CONCLUDE_0_0: prop('hPP') },
    }] } });
    expect(result).toContain('have h := (calc\n    distance {A, A}ᵤ = 0 := by conclude [hPP])\n');
  });
  test('distance and zero blocks survive a Blockly round trip and generate Lean', () => {
    const ws = new Blockly.Workspace();
    const calc = Blockly.serialization.blocks.append({
      type: 'tactic_calc', extraState: { bubbleCounts: [0, 0] },
      fields: { NAME: 'h', REL_0: 'EQ', REL_1: 'LT' },
      inputs: { LHS: dist('A', 'A'), RHS_0: { block: { type: 'term_zero' } },
        RHS_1: dist('A', 'B'), CONCLUDE_0_0: prop('hAA'), CONCLUDE_1_0: prop('hpos') },
    }, ws);
    expect(calc.getField('LHS')).toBeNull();
    expect(calc.getInputTargetBlock('LHS')?.type).toBe('euclid_distance');
    const saved = Blockly.serialization.workspaces.save(ws);
    const expected = code(saved);
    expect(expected).toContain('distance {A, A}ᵤ = 0 := by conclude [hAA]');
    expect(expected).toContain('_ < distance {A, B}ᵤ := by conclude [hpos]');
    Blockly.serialization.workspaces.load(saved, ws);
    expect(code(Blockly.serialization.workspaces.save(ws))).toBe(expected);
    ws.dispose();
  });
  test('legacy arbitrary expressions migrate without changing the original or Lean output', () => {
    const old = { blocks: { blocks: [{ type: 'tactic_calc', extraState: { bubbleCounts: [0, 0] },
      fields: { NAME: 'h', LHS: 'x + y', RHS_0: 'y + x', REL_0: 'EQ', RHS_1: 'z', REL_1: 'LEQ' },
      inputs: { CONCLUDE_0_0: prop('h1'), CONCLUDE_1_0: prop('h2') },
    }] } };
    const migrated = migrateCalcInputs(old);
    expect(old.blocks.blocks[0].fields.LHS).toBe('x + y');
    expect(migrateCalcInputs(migrated)).toEqual(migrated);
    const ws = new Blockly.Workspace();
    Blockly.serialization.workspaces.load(migrated, ws);
    expect(code(Blockly.serialization.workspaces.save(ws))).toBe(code(old));
    ws.dispose();
  });
});
