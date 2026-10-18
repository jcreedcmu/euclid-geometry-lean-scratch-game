/**
 * Convert a serialized Blockly workspace to Lean code.
 */

import type { BlocklyState } from './Blockly';
import { noArgTacticTypes } from './tacticData';

// Type definitions for the serialized block structure
export interface SerializedBlock {
  type: string;
  id?: string;
  x?: number;
  y?: number;
  fields?: Record<string, string>;
  inputs?: Record<string, { block?: SerializedBlock; shadow?: SerializedBlock }>;
  next?: { block?: SerializedBlock };
  data?: string;
}

export interface SerializedWorkspace {
  blocks?: {
    languageVersion?: number;
    blocks?: SerializedBlock[];
  };
}

// Intermediate representation: chunks of code with optional block ownership
type CodeChunk = {
  text: string;
  blockId?: string;
};

// Output types
export type SourceInfo = {
  id: string;
  startLineCol: [number, number];
  endLineCol: [number, number];
};

export type WorkspaceToLeanResult = {
  leanCode: string;
  /** Narrow per-id ranges: each block's own emitted tokens, plus the synthetic
   * `emptyArmId` anchor ids. Pill ranges are derived from these. */
  sourceInfo: SourceInfo[];
  /** Broad per-block spans: each block's entire rendered text, including
   * descendant blocks and synthesized `skip` anchors. These nest
   * hierarchically; used to attribute a diagnostic to the narrowest containing
   * block when no pill range covers it. */
  blockRanges: SourceInfo[];
};

// Helper to create a chunk with block ID
function chunk(text: string, blockId?: string): CodeChunk {
  return { text, blockId };
}

// Helper to create chunks without block ID (plain text)
function text(t: string): CodeChunk {
  return { text: t };
}

/**
 * Synthetic `sourceInfo` id for an empty statement-input arm. When a tactic
 * synthesizes a placeholder (e.g. `· skip`) for an empty sub-proof, emit it as
 * a chunk keyed by this id so the arm has an addressable source position. The
 * goal-marker resolver reconstructs the same key.
 */
export function emptyArmId(blockId: string, inputName: string): string {
  return `${blockId}::${inputName}`;
}

function inputBlock(input: { block?: SerializedBlock; shadow?: SerializedBlock } | undefined): SerializedBlock | undefined {
  return input?.block ?? input?.shadow;
}

function collectSequentialFields(
  fields: Record<string, string>,
  firstName: string,
  nextPrefix: string,
): string[] {
  const names: string[] = [];
  if (firstName in fields) names.push(fields[firstName]);
  for (let i = 1; `${nextPrefix}${i}` in fields; i++) {
    names.push(fields[`${nextPrefix}${i}`]);
  }
  return names;
}

function collectSequentialInputs(
  inputs: Record<string, { block?: SerializedBlock; shadow?: SerializedBlock }>,
  firstInputName: string,
  nextInputPrefix: string,
  separator: string,
): CodeChunk[] {
  const chunks: CodeChunk[] = [];
  const appendArg = (inputName: string) => {
    const inputChunks = blockToChunks(inputBlock(inputs[inputName]), '');
    if (inputChunks.every(c => c.text.length === 0)) return;
    if (chunks.length > 0) chunks.push(text(separator));
    chunks.push(...inputChunks);
  };

  appendArg(firstInputName);
  for (let i = 1; inputs[`${nextInputPrefix}${i}`]; i++) {
    appendArg(`${nextInputPrefix}${i}`);
  }
  return chunks;
}

/**
 * If a tactic-body slot is empty, fill it with `skip` so the resulting
 * Lean still parses and elaborates as a real proof attempt with an
 * "unsolved goals" diagnostic. The diagnostic carries the goal state at
 * that hole, which is exactly what we want to display to the player.
 *
 * `skip` is preferred over `sorry` because it doesn't make the
 * declaration "succeed" with a warning — the proof legitimately fails
 * with unsolved goals, and `LevelEvaluator` reports the level as
 * incomplete (`complete: false`).
 */
function bodyOrSkip(
  bodyChunks: CodeChunk[],
  indent: string,
  blockId: string,
  inputName: string,
): CodeChunk[] {
  if (bodyChunks.length === 0) {
    // Key the placeholder so an empty body is still an addressable source
    // position (e.g. for a goal-position marker that targets this input).
    return [chunk(`${indent}skip\n`, emptyArmId(blockId, inputName))];
  }
  return bodyChunks;
}

/**
 * Like `bodyOrSkip`, but **always** ends the body with a `skip` anchor — even
 * when the body is non-empty. This gives the body's *end* an observable,
 * addressable position (keyed by `emptyArmId`) for the status pill that governs
 * it: querying goals at the trailing `skip` yields the proof's end-state ("no
 * goals" when complete, the remaining goal when not), and an `unsolved goals`
 * diagnostic for an incomplete body lands in that same gap.
 *
 * `skip` is a no-op even with no goals, so the trailing anchor is safe after a
 * complete proof. See `plans/pill-position-mapping.md`.
 */
function bodyWithSkipAnchor(
  bodyChunks: CodeChunk[],
  indent: string,
  blockId: string,
  inputName: string,
): CodeChunk[] {
  return [...bodyChunks, chunk(`${indent}skip\n`, emptyArmId(blockId, inputName))];
}

/**
 * Generate code chunks from a single block and its children.
 */
function blockToChunks(
  block: SerializedBlock | undefined,
  indent: string = '',
  noFirstIndent: boolean = false
): CodeChunk[] {
  if (!block) return [];

  const tp = block.type;
  const fields = block.fields ?? {};
  const inputs = block.inputs ?? {};
  const blockId = block.id;
  const valueText = (name: string, fallback: string): string => {
    const value = blockToChunks(inputBlock(inputs[name]), '').map(c => c.text).join('').trim();
    return value || fallback;
  };

  let chunks: CodeChunk[] = [];

  // Add indent unless noFirstIndent is set
  const indentChunk = noFirstIndent ? [] : [text(indent)];

  switch (tp) {
    case 'lemma': {
      const name = fields['THEOREM_NAME'] ?? 'unnamed';
      const declaration = fields['THEOREM_DECLARATION'] ?? '';
      const proofChunks = blockToChunks(inputBlock(inputs['LEMMA_PROOF']), indent + '  ');
      // THEOREM_DECLARATION should contain the full signature, e.g. "(a b : ℕ) : a + b = b + a"
      chunks = [
        chunk(`theorem ${name} ${declaration} := by\n`, blockId),
        ...bodyWithSkipAnchor(proofChunks, indent + '  ', blockId, 'LEMMA_PROOF'),
      ];
      break;
    }

    case 'term_even_neg': {
      chunks = [chunk('EuclidArithmetic.EvenNeg', blockId)];
      break;
    }

    case 'term_odd_neg': {
      chunks = [chunk('EuclidArithmetic.OddNeg', blockId)];
      break;
    }

    case 'term_evens_sum': {
      chunks = [chunk('EuclidArithmetic.EvensSum', blockId)];
      break;
    }

    case 'term_odd_plus_even': {
      chunks = [chunk('EuclidArithmetic.OddPlusEven', blockId)];
      break;
    }

    case 'term_odd_plus_odd': {
      chunks = [chunk('EuclidArithmetic.OddPlusOdd', blockId)];
      break;
    }

    case 'term_even_mul': {
      chunks = [chunk('EuclidArithmetic.even_mul', blockId)];
      break;
    }

    case 'prop':
    case 'prop_dynamic': {
      const value = block.data ?? fields['PROP_NAME'] ?? '';
      chunks = [chunk(value, blockId)];
      break;
    }

    case 'prop_declaration': {
      const decl = fields['VARIABLE_DECL'] ?? '';
      const def = fields['VARIABLE_DEF'] ?? '';
      chunks = [chunk(`(${decl} : ${def})`, blockId)];
      // Chain to next variable declaration
      if (block.next?.block) {
        chunks.push(...blockToChunks(block.next.block, ''));
      }
      return chunks; // Early return - no indent prefix for prop_declaration
    }

    case 'euclid_construct_line': {
      const line = fields['LINE'] ?? 'l';
      const point1 = fields['POINT1'] ?? 'A';
      const point2 = fields['POINT2'] ?? 'B';
      const point1Fact = fields['POINT1_FACT'] ?? 'hAl';
      const point2Fact = fields['POINT2_FACT'] ?? 'hBl';
      chunks = [...indentChunk, chunk(
        `rcases line_of_pts ${point1} ${point2} with ⟨${line}, ${point1Fact}, ${point2Fact}⟩\n`,
        blockId,
      )];
      break;
    } 

    case 'euclid_construct_circle': {
      const circle = fields['CIRCLE'] ?? 'α';
      const inputText = (name: string, fallback: string): string => {
        const value = blockToChunks(inputs[name]?.block, '').map(c => c.text).join('').trim();
        return value || fallback;
      };
      const center = inputText('CENTER', 'A');
      const point = inputText('POINT', 'B');
      const centerFact = fields['CENTER_FACT'] ?? 'hCenter';
      const pointFact = fields['POINT_FACT'] ?? 'hOnCircle';
      const ne = inputText('NE', 'hAB');
      chunks = [...indentChunk, chunk(
        `choose ${circle} ${centerFact} ${pointFact} using ` +
        `circle_of_ne (A := ${center}) (B := ${point}) (by\n` +
        `    solve_by_elim [${ne}, Ne.symm (${ne})])\n`,
        blockId,
      )];
      break;
    }

    case 'euclid_circle_intersection': {
      const fact = fields['FACT'] ?? 'hαβ';
      const inputText = (name: string, fallback: string): string => {
        const value = blockToChunks(inputs[name]?.block, '').map(c => c.text).join('').trim();
        return value || fallback;
      };
      const circle1 = inputText('CIRCLE1', 'α');
      const circle2 = inputText('CIRCLE2', 'β');
      const point1 = inputText('POINT1', 'A');
      const point2 = inputText('POINT2', 'B');
      const point2On1 = inputText('POINT2_ON_1', 'hBα');
      const point1On2 = inputText('POINT1_ON_2', 'hAβ');
      const point1Inside1 = blockToChunks(inputs['POINT1_INSIDE_1']?.block, '');
      const point2Inside2 = blockToChunks(inputs['POINT2_INSIDE_2']?.block, '');
      chunks = [
        ...indentChunk,
        chunk(
          `have ${fact} : CirclesInter ${circle1} ${circle2} := ` +
          `circlesInter_of_inside_on (A := ${point1}) (B := ${point2}) ` +
          `${point2On1} ${point1On2} (`,
          blockId,
        ),
        ...point1Inside1,
        text(') ('),
        ...point2Inside2,
        text(')\n'),
      ];
      break;
    }

    case 'euclid_center_inside': {
      const centerFact = blockToChunks(inputs['CENTER_FACT']?.block, '');
      const onCircleFact = blockToChunks(inputs['ON_CIRCLE_FACT']?.block, '');
      chunks = [
        chunk('center_inside', blockId),
        ...(centerFact.length > 0 ? [text(' '), ...centerFact] : []),
        ...(onCircleFact.length > 0 ? [text(' '), ...onCircleFact] : []),
      ];
      break;
    }

    case 'euclid_circles_intersect': {
      const fact = fields['FACT'] ?? 'hαβ';
      const circle1 = fields['CIRCLE1'] ?? 'α';
      const circle2 = fields['CIRCLE2'] ?? 'β';
      const bOn1 = fields['B_ON_1'] ?? 'hBα';
      const aOn2 = fields['A_ON_2'] ?? 'hAβ';
      const aCenter1 = fields['A_CENTER_1'] ?? 'hAα';
      const bCenter2 = fields['B_CENTER_2'] ?? 'hBβ';
      chunks = [...indentChunk, chunk(
        `have ${fact} : CirclesInter ${circle1} ${circle2} := ` +
        `circlesInter_of_inside_on ${bOn1} ${aOn2} ` +
        `(center_inside ${aCenter1} ${bOn1}) (center_inside ${bCenter2} ${aOn2})\n`,
        blockId,
      )];
      break;
    }

    case 'euclid_choose_triangle_vertex': {
      const point = fields['POINT'] ?? 'C';
      const on1 = fields['ON1'] ?? 'hCα';
      const on2 = fields['ON2'] ?? 'hCβ';
      const inter = blockToChunks(inputs['INTER']?.block, '').map(c => c.text).join('').trim() || 'hαβ';
      chunks = [...indentChunk, chunk(
        `choose ${point} ${on1} ${on2} using point_of_circlesinter ${inter}\n`,
        blockId,
      )];
      break;
    }

    case 'euclid_equal_radii': {
      const fact = fields['FACT'] ?? 'hRadii';
      const left = fields['LEFT'] ?? 'distance {A, C}ᵤ';
      const right = fields['RIGHT'] ?? 'distance {A, B}ᵤ';
      const inputText = (name: string, fallback: string): string => {
        const value = blockToChunks(inputs[name]?.block, '').map(c => c.text).join('').trim();
        return value || fallback;
      };
      const centerFact = inputText('CENTER_FACT', 'hAα');
      const point1Fact = inputText('POINT1_FACT', 'hCα');
      const point2Fact = inputText('POINT2_FACT', 'hBα');
      chunks = [...indentChunk, chunk(
        `have ${fact} : ${left} = ${right} := by\n` +
        `    first | simpa only [distance_comm] using ` +
        `distance_eq_of_oncircle ${centerFact} ${point1Fact} ${point2Fact} ` +
        `| simpa only [distance_comm] using ` +
        `(distance_eq_of_oncircle ${centerFact} ${point1Fact} ${point2Fact}).symm\n`,
        blockId,
      )];
      break;
    }

    case 'euclid_finish_equilateral': {
      const radius1 = fields['RADIUS1'] ?? 'hACAB';
      const radius2 = fields['RADIUS2'] ?? 'hBCBA';
      chunks = [...indentChunk, chunk(
        `apply And.intro ${radius1} ${radius2}\n`, blockId,
      )];
      break;
    }

    case 'euclid_distance': {
      chunks = [chunk(`distance {${valueText('POINT1', '_')}, ${valueText('POINT2', '_')}}ᵤ`, blockId)];
      break;
    }
    case 'term_zero': {
      chunks = [chunk('0', blockId)];
      break;
    }
    case 'euclid_dist_self': {
      const point = valueText('POINT', 'P');
      chunks = [...indentChunk, chunk(
        `have ${fields['FACT'] ?? 'hPP'} : distance {${point}, ${point}}ᵤ = 0 := dist_self ${point}\n`, blockId,
      )];
      break;
    }

    case 'euclid_dist_pos': {
      if (block.inputs?.DISTANCE) {
        const distance = valueText('DISTANCE', '_');
        const ne = valueText('NE', '_');
        chunks = [...indentChunk, chunk(
          `have ${fields['FACT'] ?? 'hpos'} : 0 < ${distance} := by\n${indent}  apply dist_pos_of_ne\n${indent}  first | apply (${ne}) | apply Ne.symm (${ne})\n`, blockId,
        )];
        break;
      }
      const point1 = valueText('POINT1', 'P');
      const point2 = valueText('POINT2', 'Q');
      const ne = valueText('NE', 'hPQ');
      const positive = `dist_pos_of_ne (P := ${point1}) (Q := ${point2}) (by first | apply (${ne}) | apply Ne.symm (${ne}))`;
      chunks = [...indentChunk, chunk(`have ${fields['FACT'] ?? 'hpos'} := ${positive}\n`, blockId)];
      break;
    }

    case 'euclid_inside_dist': {
      const point = valueText('POINT', 'C');
      const circle = valueText('CIRCLE', 'α');
      const center = valueText('CENTER_FACT', 'hAα');
      const on = valueText('ON_FACT', 'hBα');
      const lt = valueText('LT_FACT', 'hC');
      chunks = [...indentChunk, chunk(
        `have ${fields['FACT'] ?? 'hCα'} : InCircle ${point} ${circle} := ` +
        `inside_of_dist_lt ${center} ${on} ${lt}\n`, blockId,
      )];
      break;
    }

    case 'euclid_radius_pos': {
      const distance = valueText('DISTANCE', 'distance {A, B}ᵤ');
      const center = valueText('CENTER_FACT', 'hAα');
      const on = valueText('ON_FACT', 'hBα');
      chunks = [...indentChunk, chunk(
        `have ${fields['FACT'] ?? 'hpos'} : 0 < ${distance} := by\n` +
        `${indent}  geometry_apply (radius_pos ${center} ${on})\n`, blockId,
      )];
      break;
    }

    case 'euclid_intersection_rule': {
      const circle1 = valueText('CIRCLE1', 'α');
      const circle2 = valueText('CIRCLE2', 'β');
      chunks = [...indentChunk, chunk(
        `have ${fields['FACT'] ?? 'hαβ'} : CirclesInter ${circle1} ${circle2} := by\n` +
        `${indent}  geometry_apply (circlesInter_of_inside_on ` +
        `${valueText('ON1', 'hBα')} ${valueText('ON2', 'hAβ')} ` +
        `${valueText('IN1', 'hAin')} ${valueText('IN2', 'hBin')})\n`, blockId,
      )];
      break;
    }

    case 'euclid_centers_line': {
      const line = valueText('LINE', 'L');
      const circle1 = valueText('CIRCLE1', 'α');
      const circle2 = valueText('CIRCLE2', 'β');
      const center1 = valueText('CENTER1', 'A');
      const center2 = valueText('CENTER2', 'B');
      chunks = [...indentChunk, chunk(
        `have ${fields['RESULT'] ?? 'hCenters'} : CentersLine ${line} ${circle1} ${circle2} := by\n` +
        `${indent}  unfold CentersLine\n` +
        `${indent}  apply Exists.intro ${center1}\n` +
        `${indent}  apply Exists.intro ${center2}\n` +
        `${indent}  apply And.intro ${valueText('NE', 'hAB')}\n` +
        `${indent}  apply And.intro ${valueText('CENTER1_FACT', 'hAα')}\n` +
        `${indent}  apply And.intro ${valueText('CENTER2_FACT', 'hBβ')}\n` +
        `${indent}  apply And.intro ${valueText('LINE1_FACT', 'hAL')} ` +
        `${valueText('LINE2_FACT', 'hBL')}\n`, blockId,
      )];
      break;
    }

    case 'euclid_same_side': {
      chunks = [...indentChunk, chunk(
        `have ${fields['RESULT'] ?? 'hSame'} : SameSide ` +
        `${valueText('POINT1', 'P')} ${valueText('POINT2', 'Q')} ` +
        `${valueText('LINE', 'L')} := by geometry_apply (${valueText('FACT', 'hPQ')})\n`, blockId,
      )];
      break;
    }

    case 'euclid_off_line_same_side': {
      chunks = [...indentChunk, chunk(
        `have ${fields['RESULT'] ?? 'hP'} := ` +
        `not_onLine_of_sameSide ${valueText('FACT', 'hPQ')}\n`, blockId,
      )];
      break;
    }

    case 'euclid_point_off_line': {
      chunks = [...indentChunk, chunk(
        `choose ${fields['POINT'] ?? 'P'} ${fields['FACT'] ?? 'hP'} using ` +
        `point_off_line ${valueText('LINE', 'L')}\n`, blockId,
      )];
      break;
    }

    case 'euclid_intersection_same_side': {
      chunks = [...indentChunk, chunk(
        `choose ${fields['POINT'] ?? 'C'} ${fields['ON1'] ?? 'hCα'} ` +
        `${fields['ON2'] ?? 'hCβ'} ${fields['SAME_SIDE'] ?? 'hCP'} using ` +
        `intersection_on_same_side ${valueText('CENTERS', 'hCenters')} ` +
        `${valueText('OFF_LINE', 'hP')} ${valueText('INTERSECT', 'hαβ')}\n`, blockId,
      )];
      break;
    }

    case 'euclid_opposite_sides': {
      const fact = valueText('FACT', 'hPQ');
      chunks = [...indentChunk, chunk(
        `have ${fields['RESULT1'] ?? 'hP'} := ${fact}.1\n` +
        `${indent}have ${fields['RESULT2'] ?? 'hQ'} := ${fact}.2.1\n`, blockId,
      )];
      break;
    }

    case 'euclid_point_opposite_side': {
      chunks = [...indentChunk, chunk(
        `choose ${fields['POINT'] ?? 'Q'} ${fields['FACT'] ?? 'hPQ'} using ` +
        `point_on_opposite_side ${valueText('OFF_LINE', 'hP')}\n`, blockId,
      )];
      break;
    }

    case 'euclid_opposite_same_side': {
      chunks = [...indentChunk, chunk(
        `have ${fields['RESULT'] ?? 'hPR'} := oppositeSides_of_opposite_sameSide ` +
        `${valueText('OPPOSITE', 'hPQ')} ${valueText('SAME_SIDE', 'hRQ')}\n`, blockId,
      )];
      break;
    }

    case 'tactic_sorry': {
      chunks = [...indentChunk, chunk(`sorry\n`, blockId)];
      break;
    }

    case 'tactic_refl': {
      chunks = [...indentChunk, chunk(`friendly_rfl\n`, blockId)];
      break;
    }

    case 'tactic_ring_nf': {
      chunks = [...indentChunk, chunk(`ring_nf\n`, blockId)];
      break;
    }

    case 'tactic_ring_step': {
      chunks = [...indentChunk, chunk(`ring_step\n`, blockId)];
      break;
    }

    case 'tactic_simp': {
      chunks = [...indentChunk, chunk(`simp\n`, blockId)];
      break;
    }

    case 'tactic_conclude': {
      const args: CodeChunk[][] = [];
      for (let i = 0; inputs[`ARG${i}`]; i++) {
        args.push(blockToChunks(inputs[`ARG${i}`]?.block, ''));
      }
      const interleaved: CodeChunk[] = [];
      for (let i = 0; i < args.length; i++) {
        if (i > 0) interleaved.push(chunk(', ', blockId));
        interleaved.push(...args[i]);
      }
      chunks = [
        ...indentChunk,
        chunk(`conclude [`, blockId),
        ...interleaved,
        chunk(`]\n`, blockId),
      ];
      break;
    }

    case 'tactic_other': {
      const name = fields['PROP_NAME'] ?? '';
      chunks = [...indentChunk, chunk(`${name}\n`, blockId)];
      break;
    }

    case 'tactic_exact':
    case 'tactic_apply':
    case 'tactic_unfold':
    case 'tactic_change':
    case 'tactic_exact_mod_cast':
    case 'tactic_cases':
    case 'tactic_induction':
    case 'tactic_obtain': {
      const tacticName = tp === 'tactic_apply' ? 'geometry_apply' : tp.replace('tactic_', '');
      const argChunks = blockToChunks(inputBlock(inputs['ARG']), '');
      if (tp === 'tactic_apply' && argChunks.map(c => c.text).join('').trim() === '') {
        chunks = [...indentChunk, chunk(`apply_missing_fact\n`, blockId)];
        break;
      }
      chunks = [
        ...indentChunk,
        chunk(`${tacticName} `, blockId),
        ...argChunks,
        chunk(`\n`, blockId),
      ];
      break;
    }

    case 'tactic_by_contra': {
      chunks = [...indentChunk, chunk(`by_contra ${fields['NAME'] ?? 'h'}\n`, blockId)];
      break;
    }

    case 'tactic_clear': {
      chunks = [...indentChunk, chunk(`clear ${fields['NAMES'] ?? ''}\n`, blockId)];
      break;
    }

    case 'tactic_by_cases': {
      const propChunks = blockToChunks(inputBlock(inputs['PROP']), '');
      chunks = [
        ...indentChunk,
        chunk(`by_cases ${fields['NAME'] ?? 'h'} : `, blockId),
        ...propChunks,
        chunk(`\n`, blockId),
      ];
      break;
    }

    // `let x := e` and `set x := e` (NAME may carry a type annotation).
    case 'tactic_let':
    case 'tactic_set': {
      const kw = tp.replace('tactic_', '');
      const valueChunks = blockToChunks(inputBlock(inputs['VALUE']), '');
      chunks = [
        ...indentChunk,
        chunk(`${kw} ${fields['NAME'] ?? 'x'} := `, blockId),
        ...valueChunks,
        chunk(`\n`, blockId),
      ];
      break;
    }

    case 'tactic_fix': {
      chunks = [...indentChunk, chunk(`intro ${fields['NAME'] ?? 'n'}\n`, blockId)];
      break;
    }

    case 'tactic_assume': {
      chunks = [...indentChunk, chunk(`intro ${fields['NAME'] ?? 'h'}\n`, blockId)];
      break;
    }

    case 'tactic_intro': {
      const names = collectSequentialFields(fields, 'NAME', 'NAME_');
      const nameStr = names.join(' ');
      chunks = [
        ...indentChunk,
        chunk(nameStr ? `intro ${nameStr}\n` : `intro\n`, blockId),
      ];
      break;
    }

    case 'tactic_use': {
      const argChunks = collectSequentialInputs(inputs, 'ARG', 'ARG', ', ');

      chunks = [
        ...indentChunk,
        // `use_only` is defined in MathlibDemo.Preamble. It matches the
        // explicitly entered facts to ∃/∧ slots by type, in any order, and
        // never searches ambient assumptions.
        chunk('use_only', blockId),
        ...(argChunks.length > 0 ? [chunk(' ', blockId), ...argChunks] : []),
        chunk(`\n`, blockId),
      ];
      break;
    }

    case 'tactic_choose': {
      const chosenNames = collectSequentialFields(fields, 'CHOSEN_NAME', 'CHOSEN_NAME_');
      const sourceChunks = blockToChunks(inputBlock(inputs['SOURCE']), '');
      chunks = [
        ...indentChunk,
        chunk(`choose ${chosenNames.join(' ')} using `, blockId),
        ...sourceChunks,
        chunk(`\n`, blockId),
      ];
      break;
    }

    // `specialize <HYP> <ARG> <ARG1> …`
    case 'tactic_specialize': {
      const hypChunks = blockToChunks(inputBlock(inputs['HYP']), '');
      const argChunks: CodeChunk[] = [];
      // A `specialize` argument only needs parentheses when it's a compound
      // term (contains a space or operator) and isn't already bracket-enclosed —
      // matching how the source proofs are written (`specialize h n` but
      // `specialize h (ε / 2)`). Simple atoms are emitted bare.
      const needsParens = (s: string): boolean => {
        const t = s.trim();
        if (t === '') return false;
        const oi = '(⟨[{'.indexOf(t[0]);
        if (oi >= 0 && t[t.length - 1] === ')⟩]}'[oi]) return false;
        // A space or arithmetic operator marks a compound term. `|` is excluded:
        // `|L|` is an atomic absolute value written bare (compound abs like
        // `|L - M| / 2` still trips the check via its space/`/`).
        return /[\s+\-*/^]/.test(t);
      };
      const emitArg = (key: string) => {
        const argBlock = inputBlock(inputs[key]);
        if (!argBlock) return;
        const inner = blockToChunks(argBlock, '');
        argChunks.push(text(' '));
        if (needsParens(inner.map(c => c.text).join(''))) {
          argChunks.push(text('('), ...inner, text(')'));
        } else {
          argChunks.push(...inner);
        }
      };
      emitArg('ARG');
      for (let i = 1; inputs[`ARG${i}`]; i++) {
        emitArg(`ARG${i}`);
      }
      chunks = [
        ...indentChunk,
        chunk(`specialize `, blockId),
        ...hypChunks,
        ...argChunks,
        chunk(`\n`, blockId),
      ];
      break;
    }

    case 'term_archprop': {
      const argChunks = blockToChunks(inputs['ARG']?.block, '');
      chunks = [
        chunk('ArchProp', blockId),
        ...(argChunks.length > 0 ? [text(' '), ...argChunks] : []),
      ];
      break;
    }

    case 'tactic_at': {
      const hypChunks = blockToChunks(inputBlock(inputs['HYP']), '');
      const hyp = hypChunks.map(c => c.text).join('');
      const bodyBlock = inputs['BODY']?.block;
      // Strip next chain so only the first tactic is processed
      const firstBlock = bodyBlock ? { ...bodyBlock, next: undefined } : undefined;
      const tacticChunks = trimTrailingNewline(blockToChunks(firstBlock, indent));
      chunks = tacticChunks.length > 0
        ? [...tacticChunks, chunk(` at ${hyp}\n`, blockId)]
        : [...indentChunk, chunk(`skip at ${hyp}\n`, blockId)];
      break;
    }

    case 'tactic_transform': {
      const from = fields['FROM'] ?? 'X';
      const to = fields['TO'] ?? 'Y';
      const proofChunks = blockToChunks(inputs['PROOF']?.block, indent + '  ');
      const trimmedProofChunks = trimTrailingNewline(
        bodyOrSkip(proofChunks, indent + '  ', blockId, 'PROOF'),
      );
      chunks = [
        ...indentChunk,
        chunk(`rewrite [show ${from} = ${to} by\n`, blockId),
        ...trimmedProofChunks,
        chunk(`]\n`, blockId),
      ];
      break;
    }

    case 'tactic_conv': {
      const bodyChunks = blockToChunks(inputBlock(inputs['BODY']), indent + '  ');
      chunks = [
        ...indentChunk,
        chunk(`conv =>\n`, blockId),
        ...bodyOrSkip(bodyChunks, indent + '  ', blockId, 'BODY'),
        // A no-op `skip` as the last conv step (conv mode, body indent) gives
        // the goal after the conv navigation an addressable position for the
        // trailing marker.
        chunk(`${indent}  skip\n`, emptyArmId(blockId, 'AFTER')),
      ];
      break;
    }

    case 'tactic_enter': {
      // `ENTER_PATH` holds the bracketed `enter` list (e.g. "[1, c]"),
      // precomputed by the server's `getConvTargets` RPC. Only valid inside
      // a `conv` block; used elsewhere it errors in Lean (intentionally).
      const path = fields['ENTER_PATH'] ?? '[]';
      chunks = [...indentChunk, chunk(`enter ${path}\n`, blockId)];
      break;
    }

    case 'tactic_have': {
      const name = fields['NAME'] ?? 'h';
      const type = fields['TYPE'] ?? 'True';
      const proofChunks = blockToChunks(inputBlock(inputs['PROOF']), indent + '  ');
      chunks = [
        ...indentChunk,
        chunk(`have ${name} : ${type} := by\n`, blockId),
        ...bodyOrSkip(proofChunks, indent + '  ', blockId, 'PROOF'),
      ];
      break;
    }

    case 'tactic_rewrite': {
      const buildEntry = (dirKey: string, srcKey: string): CodeChunk[] => {
        const arrow = fields[dirKey] === 'LEFT' ? '← ' : '';
        const src = blockToChunks(inputBlock(inputs[srcKey]), indent + '  ', true);
        return arrow ? [chunk(arrow, blockId), ...src] : src;
      };
      const entries: CodeChunk[][] = [buildEntry('DIRECTION_TYPE', 'REWRITE_SOURCE')];
      for (let i = 1; inputs[`REWRITE_SOURCE_${i}`]; i++) {
        entries.push(buildEntry(`DIRECTION_TYPE_${i}`, `REWRITE_SOURCE_${i}`));
      }
      const interleaved: CodeChunk[] = [];
      for (let i = 0; i < entries.length; i++) {
        if (i > 0) interleaved.push(chunk(', ', blockId));
        interleaved.push(...entries[i]);
      }
      chunks = [
        ...indentChunk,
        chunk(`rewrite [`, blockId),
        ...interleaved,
        chunk(`]\n`, blockId),
      ];
      break;
    }

    case 'tactic_rewrite_at': {
      const sourceChunks = blockToChunks(inputBlock(inputs['REWRITE_SOURCE']), indent + '  ', true);
      const targetChunks = blockToChunks(inputBlock(inputs['REWRITE_TARGET']), indent + '  ', true);
      chunks = [
        ...indentChunk,
        chunk(`rewrite [`, blockId),
        ...sourceChunks,
        chunk(`] at `, blockId),
        ...targetChunks,
        chunk(`\n`, blockId),
      ];
      break;
    }

    case 'tactic_constructor': {
      const body1Chunks = blockToChunks(inputBlock(inputs['BODY1']), indent + '  ');
      const body2Chunks = blockToChunks(inputBlock(inputs['BODY2']), indent + '  ');

      // Replace first indent with bullet for each body, and always append a
      // trailing `skip` anchor (keyed by a synthetic id) so the arm's end is an
      // observable, addressable position for its status pill — an empty branch
      // becomes `· skip`, a filled one ends with a `skip` continuation line.
      const bulletize = (bodyChunks: CodeChunk[], inputName: string): CodeChunk[] => {
        if (bodyChunks.length === 0) {
          // Empty arm: the bullet carries the `skip` anchor → `· skip`.
          return [text(`${indent}· `), chunk(`skip\n`, emptyArmId(blockId, inputName))];
        }
        // Filled arm: bullet the first tactic, append a `skip` continuation.
        const bulleted = bodyChunks[0].text === indent + '  '
          ? [text(`${indent}· `), ...bodyChunks.slice(1)]
          : bodyChunks;
        return [...bulleted, chunk(`${indent}  skip\n`, emptyArmId(blockId, inputName))];
      };

      chunks = [
        ...indentChunk,
        chunk(`constructor\n`, blockId),
        ...bulletize(body1Chunks, 'BODY1'),
        ...bulletize(body2Chunks, 'BODY2'),
      ];
      break;
    }

    case 'tactic_show': {
      const goalChunks = blockToChunks(inputBlock(inputs['GOAL']), '');
      const proofChunks = blockToChunks(inputBlock(inputs['PROOF']), indent + '  ');

      // Remove trailing newline from proof
      const trimmedProofChunks = trimTrailingNewline(
        bodyOrSkip(proofChunks, indent + '  ', blockId, 'PROOF'),
      );

      chunks = [
        chunk(`show `, blockId),
        ...goalChunks,
        chunk(` by\n`, blockId),
        ...trimmedProofChunks,
      ];
      break;
    }

    case 'tactic_calc': {
      const name = fields['NAME'] ?? 'h';
      const lhs = valueText('LHS', fields['LHS'] ?? '_');
      const relSym = (r: string | undefined) =>
        ({ 'LEQ': '≤', 'LT': '<' } as Record<string, string>)[r ?? ''] ?? '=';
      const concludeArgs = (stepIdx: number): string => {
        const parts: string[] = [];
        for (let j = 0; inputs[`CONCLUDE_${stepIdx}_${j}`]; j++) {
          const argChunks = blockToChunks(inputs[`CONCLUDE_${stepIdx}_${j}`]?.block, '');
          const text = argChunks.map(c => c.text).join('').trim();
          if (text) parts.push(text);
        }
        return parts.join(', ');
      };
      chunks = [
        ...indentChunk,
        chunk(`have ${name} := (calc\n`, blockId),
        chunk(`${indent}  ${lhs} ${relSym(fields['REL_0'])} ${valueText('RHS_0', fields['RHS_0'] ?? '_')} := by conclude [${concludeArgs(0)}]\n`, blockId),
      ];
      for (let i = 1; `RHS_${i}` in fields || `RHS_${i}` in inputs || `REL_${i}` in fields; i++) {
        chunks.push(chunk(`${indent}  _ ${relSym(fields[`REL_${i}`])} ${valueText(`RHS_${i}`, fields[`RHS_${i}`] ?? '_')} := by conclude [${concludeArgs(i)}]\n`, blockId));
      }
      const lastRow = chunks[chunks.length - 1];
      lastRow.text = lastRow.text.replace(/\n$/, ')\n');
      break;
    }

    default:
      // No-arg tactic blocks (literal closers + plain no-arg): a `tactic_<name>`
      // in `noArgTacticTypes` emits the bare `<name>` with no per-tactic case.
      if (noArgTacticTypes.has(tp)) {
        chunks = [...indentChunk, chunk(`${tp.replace('tactic_', '')}\n`, blockId)];
        break;
      }
      console.warn(`[workspaceToLean] Unknown block type: ${tp}`);
      return [];
  }

  // Handle chained blocks (next connection) for tactics
  // Note: prop_declaration returns early with its own next handling
  if (block.next?.block) {
    chunks.push(...blockToChunks(block.next.block, indent));
  }

  return chunks;
}

/**
 * Remove trailing newline from the last chunk if present.
 */
function trimTrailingNewline(chunks: CodeChunk[]): CodeChunk[] {
  if (chunks.length === 0) return chunks;
  const last = chunks[chunks.length - 1];
  if (last.text.endsWith('\n')) {
    return [
      ...chunks.slice(0, -1),
      { ...last, text: last.text.slice(0, -1) },
    ];
  }
  return chunks;
}

/**
 * Flatten chunks into a string and compute source info.
 */
function flattenChunks(chunks: CodeChunk[]): { leanCode: string; sourceInfo: SourceInfo[] } {
  let leanCode = '';
  let line = 0;
  let col = 0;

  // Track block ranges: blockId -> { start, end }
  const blockRanges = new Map<string, { start: [number, number]; end: [number, number] }>();

  for (const chunk of chunks) {
    const startLine = line;
    const startCol = col;

    // Update position as we add text
    // Use index-based loop to count UTF-16 code units (LSP convention)
    // rather than Unicode codepoints (which for...of would give)
    for (let i = 0; i < chunk.text.length; i++) {
      if (chunk.text[i] === '\n') {
        line++;
        col = 0;
      } else {
        col++;
      }
    }

    leanCode += chunk.text;

    // Track block range
    if (chunk.blockId) {
      const existing = blockRanges.get(chunk.blockId);
      if (existing) {
        // Extend the range
        existing.end = [line, col];
      } else {
        // New range
        blockRanges.set(chunk.blockId, {
          start: [startLine, startCol],
          end: [line, col],
        });
      }
    }
  }

  // Convert to SourceInfo array
  const sourceInfo: SourceInfo[] = [];
  for (const [id, range] of blockRanges) {
    sourceInfo.push({
      id,
      startLineCol: range.start,
      endLineCol: range.end,
    });
  }

  return { leanCode, sourceInfo };
}

/**
 * Compute a broad textual span for each block: the bounding box of its own
 * (narrow) range plus those of all its descendants and its synthesized `skip`
 * anchors. These nest hierarchically — a diagnostic not covered by any pill
 * range can be blamed on the narrowest block range that contains it.
 *
 * Derived purely from the narrow `sourceInfo` + the block tree; no extra data
 * threaded through codegen. A block contributes nothing if it (and its
 * descendants) emitted no tracked text, so unrendered inputs can't over-extend
 * a span.
 */
function computeBlockRanges(topBlocks: SerializedBlock[], sourceInfo: SourceInfo[]): SourceInfo[] {
  type Range = { start: [number, number]; end: [number, number] };
  const narrow = new Map(sourceInfo.map((s) => [s.id, s]));
  const out: SourceInfo[] = [];

  const before = (a: [number, number], b: [number, number]) =>
    a[0] < b[0] || (a[0] === b[0] && a[1] < b[1]);
  const asRange = (s: SourceInfo | undefined): Range | undefined =>
    s ? { start: s.startLineCol, end: s.endLineCol } : undefined;
  const merge = (a: Range | undefined, b: Range | undefined): Range | undefined => {
    if (!a) return b;
    if (!b) return a;
    return {
      start: before(a.start, b.start) ? a.start : b.start,
      end: before(a.end, b.end) ? b.end : a.end,
    };
  };

  const visit = (block: SerializedBlock): Range | undefined => {
    const id = block.id;
    let r = asRange(id ? narrow.get(id) : undefined);
    // Synthesized `skip` anchors this block emits are keyed `${id}::${input}`.
    if (id) {
      for (const s of sourceInfo) {
        if (s.id.startsWith(`${id}::`)) r = merge(r, asRange(s));
      }
    }
    // Children: each input slot's block, plus that block's next-chain.
    for (const input of Object.values(block.inputs ?? {})) {
      for (let c = input.block ?? input.shadow; c; c = c.next?.block) {
        r = merge(r, visit(c));
      }
    }
    if (id && r) out.push({ id, startLineCol: r.start, endLineCol: r.end });
    return r;
  };

  for (const top of topBlocks) {
    for (let b: SerializedBlock | undefined = top; b; b = b.next?.block) visit(b);
  }
  return out;
}

/**
 * Convert a serialized Blockly workspace to Lean code with source mapping.
 *
 * @param workspace - The serialized workspace state (from blockly.serialization.workspaces.save)
 * @returns The generated Lean code and source info mapping block IDs to positions
 */
export function workspaceToLean(workspace: BlocklyState): WorkspaceToLeanResult {
  const ws = workspace as SerializedWorkspace;
  const allTopBlocks = ws.blocks?.blocks ?? [];

  // Only process lemma blocks (main theorems), ignore loose tactics or other blocks
  const lemmaBlocks = allTopBlocks.filter(block => block.type === 'lemma');

  const allChunks: CodeChunk[] = [];

  for (let i = 0; i < lemmaBlocks.length; i++) {
    const chunks = blockToChunks(lemmaBlocks[i], '');
    allChunks.push(...chunks);

    // Add blank line between top-level blocks
    if (i < lemmaBlocks.length - 1) {
      allChunks.push(text('\n'));
    }
  }

  const { leanCode, sourceInfo } = flattenChunks(allChunks);
  const blockRanges = computeBlockRanges(lemmaBlocks, sourceInfo);
  return { leanCode, sourceInfo, blockRanges };
}
