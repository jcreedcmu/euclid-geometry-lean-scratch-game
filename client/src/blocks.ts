import * as blockly from 'blockly';
import { FieldLabelSerializable, FieldTextInput, FieldConfig } from 'blockly';
import { attachAbbreviationRewriter } from './abbreviations';
import { leanGeometryText, studentFacingGeometryText } from './studentFacing';
import './FieldProofStatus';
import './FieldGoalMarker';
import { noArgTactics } from './tacticData';

/*
Adapted from https://github.com/aneilmac/blockly-plugin-lean under the Apache 2.0 license
*/

// Aliased so `defineBlocksWithoutMarkers` can call the real Blockly API
// without the project-wide `defineBlocksWithJsonArray(` → wrapper rewrite
// turning it into infinite recursion.
const defineBlocksRaw = blockly.defineBlocksWithJsonArray.bind(blockly);

/** Omit tactic goal markers, but keep the main theorem's proof status badge. */
function defineBlocksWithoutMarkers(defs: Array<Record<string, unknown>>): void {
  defineBlocksRaw(defs.map(def => {
    const result = { ...def };
    const omitMarker = (arg: { type?: string }) =>
      arg.type === 'field_goal_marker'
      || (arg.type === 'field_proof_status' && def.type !== 'lemma');
    for (const key of Object.keys(def)) {
      if (!/^args\d+$/.test(key) || !Array.isArray(def[key])) continue;
      const args = def[key] as Array<{ type?: string }>;
      const kept: typeof args = [];
      const renumber = new Map<number, number>();
      for (let i = 0; i < args.length; i++) {
        const arg = args[i];
        const marker = omitMarker(arg);
        const trailingSpacer = i > 0 && arg.type === 'input_dummy'
          && omitMarker(args[i - 1]);
        if (marker || trailingSpacer) continue;
        kept.push(arg);
        renumber.set(i + 1, kept.length);
      }
      result[key] = kept;
      const messageKey = key.replace('args', 'message');
      if (typeof def[messageKey] === 'string') {
        result[messageKey] = (def[messageKey] as string)
          .replace(/%(\d+)/g, (_match, number: string) => {
            const next = renumber.get(Number(number));
            return next ? `%${next}` : '';
          })
          .trim();
      }
    }
    return result;
  }));
}

/**
 * Custom field for theorem statements with monospace styling.
 *
 * The *serialized* value is the raw Lean declaration consumed by
 * `workspaceToLean` for codegen. The *displayed* text can be replaced
 * at runtime via `setDisplayOverride` — levels use this to swap in a
 * hand-authored decomposed view (`Objects: … / Assumptions: … / Goal:
 * …`) without touching the serialized value. When the displayed text
 * contains `\n`, it's rendered as multiple lines via `<tspan>` elements
 * (SVG `<text>` itself ignores newlines).
 */
export class FieldTheoremStatement extends FieldLabelSerializable {
  private displayOverride: string | null = null;

  constructor(value?: string) {
    super(value ?? '');
  }

  initView(): void {
    super.initView();
    if (this.textElement_) {
      blockly.utils.dom.addClass(this.textElement_, 'blocklyMonospace');
    }
  }

  /** Replace the rendered label with `text`, or restore the serialized
   * value when `text` is null. Doesn't affect `getValue()` or what the
   * workspace serializer writes. */
  setDisplayOverride(text: string | null): void {
    if (this.displayOverride === text) return;
    this.displayOverride = text;
    this.forceRerender();
  }

  getText(): string {
    return this.displayOverride ?? super.getText();
  }

  /** If the raw text has newlines, split it into `<tspan>` children and
   * resize to the resulting bounding box.
   *
   * Two quirks of Blockly's default rendering we have to work around:
   *   - `getDisplayText_()` runs `text.replace(/\s/g, NBSP)`, which
   *     collapses our `\n`s to non-breaking spaces before they ever
   *     reach the DOM. We go through `getText()` directly.
   *   - `super.render_()` inserts a single `Text` node (the field's
   *     persistent `textContent_`). For multi-line, we replace that
   *     with tspans. To stay consistent across repeated renders (and
   *     across transitions back to single-line), we always fully
   *     rebuild the tspans. */
  protected override render_(): void {
    super.render_();
    if (!this.textElement_) return;
    const text = this.getText();

    // Strip any text / tspan children we (or super) added.
    while (this.textElement_.firstChild) {
      this.textElement_.removeChild(this.textElement_.firstChild);
    }

    const lines = text.split('\n');
    const svgNs = 'http://www.w3.org/2000/svg';
    for (let i = 0; i < lines.length; i++) {
      const tspan = document.createElementNS(svgNs, 'tspan');
      tspan.setAttribute('x', '0');
      if (i > 0) tspan.setAttribute('dy', '1.2em');
      // Non-breaking space for empty lines so each tspan retains height.
      // Also apply the same whitespace→NBSP substitution Blockly would
      // have done (leading spaces on SVG text otherwise collapse).
      tspan.textContent = lines[i].length > 0
        ? lines[i].replace(/ /g, '\u00A0')
        : '\u00A0';
      this.textElement_.appendChild(tspan);
    }

    try {
      const bbox = this.textElement_.getBBox();
      this.size_.width = bbox.width;
      this.size_.height = bbox.height;
    } catch {
      // getBBox can throw for detached DOM; leave size_ as set by super.
    }
  }

  static fromJson(options: FieldConfig & { text?: string }): FieldTheoremStatement {
    return new FieldTheoremStatement(options.text);
  }
}

/**
 * Custom editable text field with monospace styling.
 */
class FieldMonospaceInput extends FieldTextInput {
  constructor(value?: string) {
    super(value ?? '');
  }

  initView(): void {
    super.initView();
    if (this.textElement_) {
      blockly.utils.dom.addClass(this.textElement_, 'blocklyMonospace');
    }
  }

  protected override showEditor_(e?: Event, quietInput?: boolean): void {
    super.showEditor_(e, quietInput);
    if (this.htmlInput_ instanceof HTMLInputElement) {
      attachAbbreviationRewriter(this.htmlInput_);
    }
  }

  static fromJson(options: FieldConfig & { text?: string }): FieldMonospaceInput {
    return new FieldMonospaceInput(options.text);
  }
}

/** An editable geometry term with separate student and Lean notations. */
export class FieldGeometryExpression extends FieldMonospaceInput {
  constructor(value?: string) {
    super(value);
    this.setValidator(leanGeometryText);
  }

  getText(): string {
    return studentFacingGeometryText(super.getText());
  }

  protected override showEditor_(e?: Event, quietInput?: boolean): void {
    super.showEditor_(e, quietInput);
    if (this.htmlInput_ instanceof HTMLInputElement) {
      this.htmlInput_.value = studentFacingGeometryText(this.getValue() ?? '');
    }
  }

  static fromJson(options: FieldConfig & { text?: string }): FieldGeometryExpression {
    return new FieldGeometryExpression(options.text);
  }
}

export type GeometryNameKind = 'point' | 'line' | 'circle';

const geometryNamePatterns: Record<GeometryNameKind, RegExp> = {
  point: /^[A-Z](?:[0-9₀-₉']*)$/u,
  line: /^[a-z](?:[0-9₀-₉']*)$/u,
  circle: /^[α-ω](?:[0-9₀-₉']*)$/u,
};

/** The game convention is semantic, not merely a choice of defaults. */
export function isGeometryName(kind: GeometryNameKind, value: string): boolean {
  return geometryNamePatterns[kind].test(value);
}

class FieldGeometryName extends FieldMonospaceInput {
  constructor(value: string, readonly kind: GeometryNameKind) {
    super(value);
    this.setValidator(candidate => isGeometryName(kind, candidate) ? candidate : null);
  }

  static fromJson(options: FieldConfig & { text?: string; kind: GeometryNameKind }): FieldGeometryName {
    return new FieldGeometryName(options.text ?? '', options.kind);
  }
}

// Register the custom field types
blockly.fieldRegistry.register('field_theorem_statement', FieldTheoremStatement);
blockly.fieldRegistry.register('field_monospace_input', FieldMonospaceInput);
blockly.fieldRegistry.register('field_geometry_expression', FieldGeometryExpression);
blockly.fieldRegistry.register('field_geometry_name', FieldGeometryName);

// Register extensions (must happen exactly once, before any block definitions)
blockly.Extensions.register('lemma_init', function(this: blockly.Block) {
  (this as blockly.BlockSvg).addClass('lemma-block');
  // THEOREM_NAME is used by codegen but not displayed; the user-visible
  // label is THEOREM_BLOCK_LABEL (e.g. "theorem foo" or "Example").
  this.getField('THEOREM_NAME')?.setVisible(false);
});

export function defineBlocks() {
  defineLemma();
  defineProposition();
  defineEuclidGeometry();
  defineTactics();
  defineMisc();
  defineExtraTactics();
  defineSpecialize();
  defineTermTheorems();
  defineCalc();
}

/** Pedagogical geometry blocks.  The editable names are display-friendly Lean
 * identifiers; each construction deliberately exposes every object and fact
 * it introduces instead of hiding proof state changes behind automation. */
function defineEuclidGeometry() {
  const ACTION_COLOUR = 205;
  const RULE_COLOUR = 260;
  const EXPRESSION_COLOUR = 230;
  defineBlocksWithoutMarkers([
    {
      type: 'euclid_construct_line',
      message0: 'Draw line %1 through %2 and %3',
      args0: [
        { type: 'field_geometry_name', name: 'LINE', text: 'l', kind: 'line' },
        { type: 'field_geometry_name', name: 'POINT1', text: 'A', kind: 'point' },
        { type: 'field_geometry_name', name: 'POINT2', text: 'B', kind: 'point' },
      ],
      message1: 'name facts %1 : first point on line, %2 : second point on line',
      args1: [
        { type: 'field_monospace_input', name: 'POINT1_FACT', text: 'hAl' },
        { type: 'field_monospace_input', name: 'POINT2_FACT', text: 'hBl' },
      ],
      previousStatement: 'tactic',
      nextStatement: 'tactic',
      colour: ACTION_COLOUR,
      tooltip: 'Draw a line through two points and name both incidence facts.',
      helpUrl: '',
    },
    {
      type: 'euclid_construct_circle',
      message0: 'Construct circle %1 centered at %2 %3',
      args0: [
        { type: 'field_geometry_name', name: 'CIRCLE', text: 'α', kind: 'circle' },
        { type: 'input_value', name: 'CENTER', check: 'proposition' },
        { type: 'input_end_row' },
      ],
      message1: 'through %1, which are distinct by %2 %3',
      args1: [
        { type: 'input_value', name: 'POINT', check: 'proposition' },
        { type: 'input_value', name: 'NE', check: 'proposition' },
        { type: 'input_end_row' },
      ],
      message2: 'name facts %1 : center, %2 : on circle %3',
      args2: [
        { type: 'field_monospace_input', name: 'CENTER_FACT', text: 'hAα' },
        { type: 'field_monospace_input', name: 'POINT_FACT', text: 'hBα' },
        { type: 'input_end_row' },
      ],
      inputsInline: true,
      previousStatement: 'tactic',
      nextStatement: 'tactic',
      colour: ACTION_COLOUR,
      tooltip: 'Construct a circle and name its facts. The inequality may be given in either direction.',
      helpUrl: '',
    },
    {
      type: 'euclid_circle_intersection',
      message0: 'Have %1 : circles %2 and %3 intersect %4',
      args0: [
        { type: 'field_monospace_input', name: 'FACT', text: 'hαβ' },
        { type: 'input_value', name: 'CIRCLE1', check: 'proposition' },
        { type: 'input_value', name: 'CIRCLE2', check: 'proposition' },
        { type: 'input_end_row' },
      ],
      message1: '%1 inside first by %2, on second by %3 %4',
      args1: [
        { type: 'input_value', name: 'POINT1', check: 'proposition' },
        { type: 'input_value', name: 'POINT1_INSIDE_1', check: 'proposition' },
        { type: 'input_value', name: 'POINT1_ON_2', check: 'proposition' },
        { type: 'input_end_row' },
      ],
      message2: '%1 inside second by %2, on first by %3 %4',
      args2: [
        { type: 'input_value', name: 'POINT2', check: 'proposition' },
        { type: 'input_value', name: 'POINT2_INSIDE_2', check: 'proposition' },
        { type: 'input_value', name: 'POINT2_ON_1', check: 'proposition' },
        { type: 'input_end_row' },
      ],
      inputsInline: true,
      previousStatement: 'tactic',
      nextStatement: 'tactic',
      colour: RULE_COLOUR,
      tooltip: 'Prove two circles intersect from reciprocal inside/on-circle witnesses.',
      helpUrl: '',
    },
    {
      type: 'euclid_center_inside',
      message0: 'center is inside using center %1 and point on circle %2',
      args0: [
        { type: 'input_value', name: 'CENTER_FACT', check: 'proposition' },
        { type: 'input_value', name: 'ON_CIRCLE_FACT', check: 'proposition' },
      ],
      inputsInline: true,
      output: 'proposition',
      colour: RULE_COLOUR,
      tooltip: 'Apply the previously proved theorem that the center of a genuine circle lies inside it.',
      helpUrl: '',
    },
    {
      type: 'euclid_circles_intersect',
      message0: 'Have %1 : circles %2 and %3 intersect %4',
      args0: [
        { type: 'field_monospace_input', name: 'FACT', text: 'hαβ' },
        { type: 'field_geometry_name', name: 'CIRCLE1', text: 'α', kind: 'circle' },
        { type: 'field_geometry_name', name: 'CIRCLE2', text: 'β', kind: 'circle' },
        { type: 'input_end_row' },
      ],
      message1: 'using circle facts %1 %2 %3',
      args1: [
        { type: 'field_monospace_input', name: 'B_ON_1', text: 'hBα' },
        { type: 'field_monospace_input', name: 'A_ON_2', text: 'hAβ' },
        { type: 'input_end_row' },
      ],
      message2: 'and center facts %1 %2 %3',
      args2: [
        { type: 'field_monospace_input', name: 'A_CENTER_1', text: 'hAα' },
        { type: 'field_monospace_input', name: 'B_CENTER_2', text: 'hBβ' },
        { type: 'input_end_row' },
      ],
      inputsInline: true,
      previousStatement: 'tactic',
      nextStatement: 'tactic',
      colour: RULE_COLOUR,
      tooltip: 'Prove that the two constructed circles intersect.',
      helpUrl: '',
    },
    {
      type: 'euclid_choose_triangle_vertex',
      message0: 'Choose intersection %1 using %2 %3',
      args0: [
        { type: 'field_geometry_name', name: 'POINT', text: 'C', kind: 'point' },
        { type: 'input_value', name: 'INTER', check: 'proposition' },
        { type: 'input_end_row' },
      ],
      message1: 'name facts %1 : on first circle, %2 : on second circle',
      args1: [
        { type: 'field_monospace_input', name: 'ON1', text: 'hCα' },
        { type: 'field_monospace_input', name: 'ON2', text: 'hCβ' },
      ],
      inputsInline: true,
      previousStatement: 'tactic',
      nextStatement: 'tactic',
      colour: ACTION_COLOUR,
      tooltip: 'Choose one point common to the two intersecting circles.',
      helpUrl: '',
    },
    {
      type: 'euclid_equal_radii',
      message0: 'Have %1 : %2 = %3 %4',
      args0: [
        { type: 'field_monospace_input', name: 'FACT', text: 'hACAB' },
        { type: 'field_geometry_expression', name: 'LEFT', text: 'distance {A, C}ᵤ' },
        { type: 'field_geometry_expression', name: 'RIGHT', text: 'distance {A, B}ᵤ' },
        { type: 'input_end_row' },
      ],
      message1: 'using center %1 and points on circle %2 %3',
      args1: [
        { type: 'input_value', name: 'CENTER_FACT', check: 'proposition' },
        { type: 'input_value', name: 'POINT1_FACT', check: 'proposition' },
        { type: 'input_value', name: 'POINT2_FACT', check: 'proposition' },
      ],
      inputsInline: true,
      previousStatement: 'tactic',
      nextStatement: 'tactic',
      colour: RULE_COLOUR,
      tooltip: 'Name the equality of two radii. The two on-circle facts may be supplied in either order.',
      helpUrl: '',
    },
    {
      type: 'euclid_finish_equilateral',
      message0: 'Conclude triangle %1%2%3 is equilateral using %4 %5',
      args0: [
        { type: 'field_geometry_name', name: 'POINT_A', text: 'A', kind: 'point' },
        { type: 'field_geometry_name', name: 'POINT_B', text: 'B', kind: 'point' },
        { type: 'field_geometry_name', name: 'POINT_C', text: 'C', kind: 'point' },
        { type: 'field_monospace_input', name: 'RADIUS1', text: 'hACAB' },
        { type: 'field_monospace_input', name: 'RADIUS2', text: 'hBCBA' },
      ],
      previousStatement: 'tactic',
      nextStatement: 'tactic',
      colour: RULE_COLOUR,
      tooltip: 'After explicitly choosing C with “use C”, supply the two equal-side facts.',
      helpUrl: '',
    },
    {
      type: 'euclid_distance',
      message0: 'dist %1 %2',
      args0: [
        { type: 'input_value', name: 'POINT1', check: 'proposition' },
        { type: 'input_value', name: 'POINT2', check: 'proposition' },
      ],
      inputsInline: true, output: 'proposition', colour: EXPRESSION_COLOUR,
      tooltip: 'The distance between two points.', helpUrl: '',
    },
    {
      type: 'term_zero', message0: '0',
      output: 'proposition', colour: EXPRESSION_COLOUR,
      tooltip: 'Zero.', helpUrl: '',
    },
    {
      type: 'euclid_dist_self',
      message0: 'Have %1 : distance from %2 to itself is zero',
      args0: [
        { type: 'field_monospace_input', name: 'FACT', text: 'hPP' },
        { type: 'input_value', name: 'POINT', check: 'proposition' },
      ],
      inputsInline: true,
      previousStatement: 'tactic', nextStatement: 'tactic', colour: RULE_COLOUR,
      tooltip: 'Name the fact that the distance from a point to itself is zero.', helpUrl: '',
    },
    {
      type: 'euclid_dist_pos',
      message0: 'Have %1 : 0 < %2; distinct using: %3',
      args0: [
        { type: 'field_monospace_input', name: 'FACT', text: 'hpos' },
        { type: 'input_value', name: 'DISTANCE', check: 'proposition' },
        { type: 'input_value', name: 'NE', check: 'proposition' },
      ],
      inputsInline: true,
      previousStatement: 'tactic', nextStatement: 'tactic', colour: RULE_COLOUR,
      tooltip: 'Name the positive-distance fact, then apply it to the goal.', helpUrl: '',
    },
    {
      type: 'euclid_inside_dist',
      message0: 'Have %1 : %2 is inside %3 %4',
      args0: [
        { type: 'field_monospace_input', name: 'FACT', text: 'hCα' },
        { type: 'input_value', name: 'POINT', check: 'proposition' },
        { type: 'input_value', name: 'CIRCLE', check: 'proposition' },
        { type: 'input_end_row' },
      ],
      message1: 'using center %1, point on circle %2, comparison %3',
      args1: [
        { type: 'input_value', name: 'CENTER_FACT', check: 'proposition' },
        { type: 'input_value', name: 'ON_FACT', check: 'proposition' },
        { type: 'input_value', name: 'LT_FACT', check: 'proposition' },
      ],
      inputsInline: true,
      previousStatement: 'tactic', nextStatement: 'tactic', colour: RULE_COLOUR,
      tooltip: 'Name the fact that a point closer than the radius is inside.', helpUrl: '',
    },
    {
      type: 'euclid_radius_pos',
      message0: 'Have %1 : 0 < %2 %3',
      args0: [
        { type: 'field_monospace_input', name: 'FACT', text: 'hpos' },
        { type: 'input_value', name: 'DISTANCE', check: 'proposition' },
        { type: 'input_end_row' },
      ],
      message1: 'using center %1 and point on circle %2',
      args1: [
        { type: 'input_value', name: 'CENTER_FACT', check: 'proposition' },
        { type: 'input_value', name: 'ON_FACT', check: 'proposition' },
      ],
      inputsInline: true,
      previousStatement: 'tactic', nextStatement: 'tactic', colour: RULE_COLOUR,
      tooltip: 'Name the fact that a circle radius is positive.', helpUrl: '',
    },
    {
      type: 'euclid_intersection_rule',
      message0: 'Have %1 : circles %2 and %3 intersect %4',
      args0: [
        { type: 'field_monospace_input', name: 'FACT', text: 'hαβ' },
        { type: 'input_value', name: 'CIRCLE1', check: 'proposition' },
        { type: 'input_value', name: 'CIRCLE2', check: 'proposition' },
        { type: 'input_end_row' },
      ],
      message1: 'using on-circle facts %1 %2 and inside facts %3 %4',
      args1: [
        { type: 'input_value', name: 'ON1', check: 'proposition' },
        { type: 'input_value', name: 'ON2', check: 'proposition' },
        { type: 'input_value', name: 'IN1', check: 'proposition' },
        { type: 'input_value', name: 'IN2', check: 'proposition' },
      ],
      inputsInline: true,
      previousStatement: 'tactic', nextStatement: 'tactic', colour: RULE_COLOUR,
      tooltip: 'Name the circle-intersection fact supplied by the reciprocal inside/on-circle rule.', helpUrl: '',
    },
    {
      type: 'euclid_centers_line',
      message0: 'Have %1 : %2 is the centers line of %3 and %4 %5',
      args0: [
        { type: 'field_monospace_input', name: 'RESULT', text: 'hCenters' },
        { type: 'input_value', name: 'LINE', check: 'proposition' },
        { type: 'input_value', name: 'CIRCLE1', check: 'proposition' },
        { type: 'input_value', name: 'CIRCLE2', check: 'proposition' },
        { type: 'input_end_row' },
      ],
      message1: 'using centers %1 %2, distinct by %3 %4',
      args1: [
        { type: 'input_value', name: 'CENTER1', check: 'proposition' },
        { type: 'input_value', name: 'CENTER2', check: 'proposition' },
        { type: 'input_value', name: 'NE', check: 'proposition' },
        { type: 'input_end_row' },
      ],
      message2: 'center facts %1 %2 and line facts %3 %4',
      args2: [
        { type: 'input_value', name: 'CENTER1_FACT', check: 'proposition' },
        { type: 'input_value', name: 'CENTER2_FACT', check: 'proposition' },
        { type: 'input_value', name: 'LINE1_FACT', check: 'proposition' },
        { type: 'input_value', name: 'LINE2_FACT', check: 'proposition' },
      ],
      inputsInline: true,
      previousStatement: 'tactic', nextStatement: 'tactic', colour: RULE_COLOUR,
      tooltip: 'Package two distinct centers and their line as CentersLine.', helpUrl: '',
    },
    {
      type: 'euclid_same_side',
      message0: 'Have %1 : %2 and %3 are on the same side of %4 using %5',
      args0: [
        { type: 'field_monospace_input', name: 'RESULT', text: 'hSame' },
        { type: 'input_value', name: 'POINT1', check: 'proposition' },
        { type: 'input_value', name: 'POINT2', check: 'proposition' },
        { type: 'input_value', name: 'LINE', check: 'proposition' },
        { type: 'input_value', name: 'FACT', check: 'proposition' },
      ],
      inputsInline: true,
      previousStatement: 'tactic', nextStatement: 'tactic', colour: RULE_COLOUR,
      tooltip: 'Use a SameSide fact.', helpUrl: '',
    },
    {
      type: 'euclid_off_line_same_side',
      message0: 'Have %1 : first point is off the line using same-side fact %2',
      args0: [
        { type: 'field_monospace_input', name: 'RESULT', text: 'hP' },
        { type: 'input_value', name: 'FACT', check: 'proposition' },
      ],
      inputsInline: true,
      previousStatement: 'tactic', nextStatement: 'tactic', colour: RULE_COLOUR,
      tooltip: 'Apply strict same-sidedness to prove a point is off the line.', helpUrl: '',
    },
    {
      type: 'euclid_point_off_line',
      message0: 'Choose point %1 off line %2, name fact %3',
      args0: [
        { type: 'field_geometry_name', name: 'POINT', text: 'P', kind: 'point' },
        { type: 'input_value', name: 'LINE', check: 'proposition' },
        { type: 'field_monospace_input', name: 'FACT', text: 'hP' },
      ],
      inputsInline: true,
      previousStatement: 'tactic', nextStatement: 'tactic', colour: ACTION_COLOUR,
      tooltip: 'Choose and name a point off a line.', helpUrl: '',
    },
    {
      type: 'euclid_intersection_same_side',
      message0: 'Choose intersection %1 on the specified side using %2 %3 %4',
      args0: [
        { type: 'field_geometry_name', name: 'POINT', text: 'C', kind: 'point' },
        { type: 'input_value', name: 'CENTERS', check: 'proposition' },
        { type: 'input_value', name: 'OFF_LINE', check: 'proposition' },
        { type: 'input_value', name: 'INTERSECT', check: 'proposition' },
      ],
      message1: 'name facts %1 %2 %3',
      args1: [
        { type: 'field_monospace_input', name: 'ON1', text: 'hCα' },
        { type: 'field_monospace_input', name: 'ON2', text: 'hCβ' },
        { type: 'field_monospace_input', name: 'SAME_SIDE', text: 'hCP' },
      ],
      inputsInline: true,
      previousStatement: 'tactic', nextStatement: 'tactic', colour: ACTION_COLOUR,
      tooltip: 'Choose the common point on the side of an off-line reference point.', helpUrl: '',
    },
    {
      type: 'euclid_opposite_sides',
      message0: 'Have %1 : first point is off the line and %2 : second point is off the line %3',
      args0: [
        { type: 'field_monospace_input', name: 'RESULT1', text: 'hP' },
        { type: 'field_monospace_input', name: 'RESULT2', text: 'hQ' },
        { type: 'input_end_row' },
      ],
      message1: 'using opposite-sides fact %1',
      args1: [{ type: 'input_value', name: 'FACT', check: 'proposition' }],
      inputsInline: true,
      previousStatement: 'tactic', nextStatement: 'tactic', colour: RULE_COLOUR,
      tooltip: 'Extract the two off-line facts from OppositeSides.', helpUrl: '',
    },
    {
      type: 'euclid_point_opposite_side',
      message0: 'Choose point %1 on the opposite side using %2, name fact %3',
      args0: [
        { type: 'field_geometry_name', name: 'POINT', text: 'Q', kind: 'point' },
        { type: 'input_value', name: 'OFF_LINE', check: 'proposition' },
        { type: 'field_monospace_input', name: 'FACT', text: 'hPQ' },
      ],
      inputsInline: true,
      previousStatement: 'tactic', nextStatement: 'tactic', colour: ACTION_COLOUR,
      tooltip: 'Choose a point strictly on the opposite side.', helpUrl: '',
    },
    {
      type: 'euclid_opposite_same_side',
      message0: 'Have %1 : opposite sides using %2 and same-side fact %3',
      args0: [
        { type: 'field_monospace_input', name: 'RESULT', text: 'hPR' },
        { type: 'input_value', name: 'OPPOSITE', check: 'proposition' },
        { type: 'input_value', name: 'SAME_SIDE', check: 'proposition' },
      ],
      inputsInline: true,
      previousStatement: 'tactic', nextStatement: 'tactic', colour: RULE_COLOUR,
      tooltip: 'Move the second point within its side while preserving opposite-sidedness.', helpUrl: '',
    },
  ]);
}

/** Blocks for the corpus-coverage tactic vocabulary (see TOOLBOX_COVERAGE.md):
 * the data-driven no-arg family plus a few tactics whose name/binding fields
 * don't fit the `singleArgTactics` factory. Single-arg tactics that *do* fit
 * (`change`, `exact_mod_cast`) live in `singleArgTactics` instead. */
function defineExtraTactics() {
  // No-arg tactic blocks (literal closers + plain no-arg), generated from data.
  // Each emits its bare name; codegen is the shared path in `workspaceToLean`.
  defineBlocksWithoutMarkers(noArgTactics.map((t) => ({
    'type': `tactic_${t.name}`,
    'message0': t.msg ?? t.name,
    'previousStatement': 'tactic',
    'nextStatement': 'tactic',
    'style': 'logic_blocks',
    'tooltip': t.tooltip,
    'helpUrl': t.name,
  })));

  defineBlocksWithoutMarkers([
    {
      // `by_contra h`
      'type': 'tactic_by_contra',
      'message0': 'by_contra %1',
      'args0': [{ 'type': 'field_monospace_input', 'name': 'NAME', 'text': 'h' }],
      'inputsInline': true,
      'previousStatement': 'tactic',
      'nextStatement': 'tactic',
      'style': 'logic_blocks',
      'tooltip': 'by_contra introduces a hypothesis negating the goal.',
      'helpUrl': 'by_contra',
    },
    {
      // `clear h1 h2 …` — the field holds space-separated hypothesis names.
      'type': 'tactic_clear',
      'message0': 'clear %1',
      'args0': [{ 'type': 'field_monospace_input', 'name': 'NAMES', 'text': 'h' }],
      'inputsInline': true,
      'previousStatement': 'tactic',
      'nextStatement': 'tactic',
      'style': 'logic_blocks',
      'tooltip': 'clear removes hypotheses from the context.',
      'helpUrl': 'clear',
    },
    {
      // `by_cases h : P`
      'type': 'tactic_by_cases',
      'message0': 'by_cases %1 : %2',
      'args0': [
        { 'type': 'field_monospace_input', 'name': 'NAME', 'text': 'h' },
        { 'type': 'input_value', 'name': 'PROP', 'check': 'proposition', 'align': 'LEFT' },
      ],
      'inputsInline': true,
      'previousStatement': 'tactic',
      'nextStatement': 'tactic',
      'style': 'logic_blocks',
      'tooltip': 'by_cases splits on whether a proposition holds.',
      'helpUrl': 'by_cases',
    },
    {
      // `let x := e` — NAME may carry a type annotation, e.g. `σ : ℕ → ℕ`.
      'type': 'tactic_let',
      'message0': 'let %1 := %2',
      'args0': [
        { 'type': 'field_monospace_input', 'name': 'NAME', 'text': 'x' },
        { 'type': 'input_value', 'name': 'VALUE', 'check': 'proposition', 'align': 'LEFT' },
      ],
      'inputsInline': true,
      'previousStatement': 'tactic',
      'nextStatement': 'tactic',
      'style': 'logic_blocks',
      'tooltip': 'let introduces a local definition.',
      'helpUrl': 'let',
    },
    {
      // `set x := e`
      'type': 'tactic_set',
      'message0': 'set %1 := %2',
      'args0': [
        { 'type': 'field_monospace_input', 'name': 'NAME', 'text': 'x' },
        { 'type': 'input_value', 'name': 'VALUE', 'check': 'proposition', 'align': 'LEFT' },
      ],
      'inputsInline': true,
      'previousStatement': 'tactic',
      'nextStatement': 'tactic',
      'style': 'logic_blocks',
      'tooltip': 'set abbreviates a term and substitutes it in the goal.',
      'helpUrl': 'set',
    },
  ]);
}

function defineTermTheorems() {
  defineBlocksWithoutMarkers([
    {
      'type': 'term_archprop',
      'message0': 'ArchProp %1',
      'args0': [
        { 'type': 'input_value', 'name': 'ARG', 'check': 'proposition' },
      ],
      'inputsInline': true,
      'output': 'proposition',
      'colour': 260,
      'tooltip': '∃ N > 0, 1/N < ε  (provide proof that ε > 0)',
      'helpUrl': '',
    },
  ]);
}

type TacticProps = { name: string, msg: string };
export const singleArgTactics: TacticProps[] = [
  { name: 'unfold', msg: 'unfold' },
  { name: 'apply', msg: 'apply' },
  { name: 'exact', msg: 'exactly' },
  { name: 'use', msg: 'use' },
  { name: 'change', msg: 'change' },
  { name: 'exact_mod_cast', msg: 'exact_mod_cast' },
];

function setDefaultPropShadow(block: blockly.Block, inputName: string) {
  const connection = block.getInput(inputName)?.connection;
  if (!connection || connection.targetBlock()) return;
  connection.setShadowState({
    type: 'prop',
    fields: {
      PROP_NAME: 'h',
    },
  });
}

function appendMultiArgInput(
  block: blockly.Block & { extraArgCount_: number },
  i: number,
) {
  const inputName = `ARG${i}`;
  block.appendValueInput(inputName).setCheck('proposition');
  block.moveInputBefore(inputName, 'CONTROLS');
  setDefaultPropShadow(block, inputName);
}

const MULTI_ARG_TACTIC_MIXIN = {
  saveExtraState: function(this: { extraArgCount_: number }) {
    return { argCount: this.extraArgCount_ };
  },
  loadExtraState: function(
    this: blockly.Block & { extraArgCount_: number },
    state: unknown,
  ) {
    const rawTarget =
      state && typeof state === 'object' && 'argCount' in state
        ? Number((state as { argCount?: number }).argCount ?? 0)
        : 0;
    const target = Number.isFinite(rawTarget)
      ? Math.max(0, Math.floor(rawTarget))
      : 0;

    while (this.extraArgCount_ < target) {
      const nextIndex = this.extraArgCount_ + 1;
      appendMultiArgInput(this, nextIndex);
      this.extraArgCount_ = nextIndex;
    }
    while (this.extraArgCount_ > target) {
      this.removeInput(`ARG${this.extraArgCount_}`);
      this.extraArgCount_ -= 1;
    }
  },
};

const PLUS_ICON_URI = 'data:image/svg+xml;utf8,' + encodeURIComponent(
  '<svg xmlns="http://www.w3.org/2000/svg" width="14" height="14">' +
  '<rect width="14" height="14" rx="2" fill="white" stroke="#666"/>' +
  '<text x="7" y="11" text-anchor="middle" font-family="sans-serif" font-size="12" font-weight="bold" fill="#333">+</text>' +
  '</svg>'
);
const MINUS_ICON_URI = 'data:image/svg+xml;utf8,' + encodeURIComponent(
  '<svg xmlns="http://www.w3.org/2000/svg" width="14" height="14">' +
  '<rect width="14" height="14" rx="2" fill="white" stroke="#666"/>' +
  '<text x="7" y="11" text-anchor="middle" font-family="sans-serif" font-size="12" font-weight="bold" fill="#333">−</text>' +
  '</svg>'
);

function multiArgTacticInit(this: blockly.Block) {
  const self = this as blockly.Block & { extraArgCount_: number };
  self.extraArgCount_ = 0;

  const plusBtn = new blockly.FieldImage(
    PLUS_ICON_URI, 14, 14, '+',
    () => {
      const nextIndex = self.extraArgCount_ + 1;
      appendMultiArgInput(self, nextIndex);
      self.extraArgCount_ = nextIndex;
    },
  );
  const minusBtn = new blockly.FieldImage(
    MINUS_ICON_URI, 14, 14, '−',
    () => {
      if (self.extraArgCount_ > 0) {
        self.removeInput(`ARG${self.extraArgCount_}`);
        self.extraArgCount_ -= 1;
      }
    },
  );
  self.getInput('CONTROLS')!
    .appendField(plusBtn, 'PLUS')
    .appendField(minusBtn, 'MINUS');
}

function defineMisc() {
  function single_arg_tactic(props: TacticProps) {
    const { name, msg } = props;
    if (name === 'use') {
      return {
        'type': `tactic_${name}`,
        'message0': `${msg} %1 %2`,
        'args0': [
          {
            'type': 'input_value',
            'name': 'ARG',
            'check': 'proposition',
            'align': 'LEFT',
          },
          {
            'type': 'input_dummy',
            'name': 'CONTROLS',
          },
        ],
        'inputsInline': true,
        'previousStatement': 'tactic',
        'nextStatement': 'tactic',
        'style': 'logic_blocks',
        'tooltip': 'Choose a witness, then list explicit facts in any order; facts are matched to goals by type.',
        'helpUrl': name,
        'mutator': 'multi_arg_tactic_buttons',
      };
    }

    const definition: Record<string, unknown> = {
      'type': `tactic_${name}`,
      'message0': `${msg} %1`,
      'args0': [
        {
          'type': 'input_value',
          'name': 'ARG',
          'check': 'proposition',
          'align': 'LEFT',
        },
      ],
      'inputsInline': false,
      'previousStatement': 'tactic',
      'nextStatement': 'tactic',
      'style': 'logic_blocks',
      'tooltip': name,
      'helpUrl': name,
    };
    if (name === 'apply') {
      definition.classes = 'tutorial-apply-block';
    }
    return definition;
  }
  defineBlocksWithoutMarkers(singleArgTactics.map(single_arg_tactic));

  if (!blockly.Extensions.isRegistered('multi_arg_tactic_buttons')) {
    blockly.Extensions.registerMutator(
      'multi_arg_tactic_buttons',
      MULTI_ARG_TACTIC_MIXIN,
      multiArgTacticInit,
    );
  }

  // `fix` introduces one named variable, without the multi-name controls.
  defineBlocksWithoutMarkers([{
    'type': 'tactic_fix',
    'message0': 'fix %1',
    'args0': [
      { 'type': 'field_monospace_input', 'name': 'NAME', 'text': 'n' },
    ],
    'previousStatement': 'tactic',
    'nextStatement': 'tactic',
    'style': 'logic_blocks',
    'tooltip': 'Name an arbitrary variable in a universal goal.',
  }]);

  defineBlocksWithoutMarkers([{
    'type': 'tactic_assume',
    'message0': 'assume %1',
    'args0': [
      { 'type': 'field_monospace_input', 'name': 'NAME', 'text': 'h' },
    ],
    'previousStatement': 'tactic',
    'nextStatement': 'tactic',
    'style': 'logic_blocks',
    'tooltip': 'Name the assumption in an implication goal.',
  }]);

  // `intro` uses square text-field slots (new names being introduced); you
  // never drag a term into them, so they read as fields rather than sockets.
  defineBlocksWithoutMarkers([{
    'type': 'tactic_intro',
    'message0': '%1 intro %2 %3 %4',
    'args0': [
      { 'type': 'field_goal_marker', 'name': 'GOAL_AT' },
      { 'type': 'field_monospace_input', 'name': 'NAME', 'text': 'h' },
      { 'type': 'input_dummy', 'name': 'EXTRA_NAMES' },
      { 'type': 'input_dummy', 'name': 'CONTROLS' },
    ],
    'inputsInline': true,
    'previousStatement': 'tactic',
    'nextStatement': 'tactic',
    'style': 'logic_blocks',
    'tooltip': 'intro',
    'helpUrl': 'intro',
    'mutator': 'intro_name_buttons',
  }]);

  if (!blockly.Extensions.isRegistered('intro_name_buttons')) {
    const appendNameField = (block: blockly.Block, index: number) =>
      block.getInput('EXTRA_NAMES')!.appendField(new FieldMonospaceInput('h'), `NAME_${index}`);
    const removeNameField = (block: blockly.Block, index: number) =>
      block.getInput('EXTRA_NAMES')!.removeField(`NAME_${index}`);

    blockly.Extensions.registerMutator(
      'intro_name_buttons',
      {
        saveExtraState: function(this: { extraArgCount_: number }) {
          return { argCount: this.extraArgCount_ };
        },
        loadExtraState: function(
          this: blockly.Block & { extraArgCount_: number },
          state: unknown,
        ) {
          const rawTarget =
            state && typeof state === 'object' && 'argCount' in state
              ? Number((state as { argCount?: number }).argCount ?? 0) : 0;
          const target = Number.isFinite(rawTarget) ? Math.max(0, Math.floor(rawTarget)) : 0;
          while (this.extraArgCount_ < target) {
            appendNameField(this, this.extraArgCount_ + 1);
            this.extraArgCount_ += 1;
          }
          while (this.extraArgCount_ > target) {
            removeNameField(this, this.extraArgCount_);
            this.extraArgCount_ -= 1;
          }
        },
      },
      function(this: blockly.Block) {
        const self = this as blockly.Block & { extraArgCount_: number };
        self.extraArgCount_ = 0;
        setDefaultPropShadow(self, 'SOURCE');
        self.getInput('CONTROLS')!
          .appendField(new blockly.FieldImage(PLUS_ICON_URI, 14, 14, '+', () => {
            appendNameField(self, self.extraArgCount_ + 1);
            self.extraArgCount_ += 1;
          }), 'PLUS')
          .appendField(new blockly.FieldImage(MINUS_ICON_URI, 14, 14, '−', () => {
            if (self.extraArgCount_ > 0) {
              removeNameField(self, self.extraArgCount_);
              self.extraArgCount_ -= 1;
            }
          }), 'MINUS');
      },
    );
  }
}

function defineLemma() {
  defineBlocksWithoutMarkers([
    {
      'type': 'lemma',
      'extensions': ['lemma_init'],
      'message0': '%1 %2 %3   %4 %5 Proof: %6 %7 %8',
      'args0': [
        {
          'type': 'field_label_serializable',
          'name': 'THEOREM_BLOCK_LABEL',
          'text': 'theorem',
        },
        {
          'type': 'field_label_serializable',
          'name': 'THEOREM_NAME',
          'text': 'theorem_name',
        },
        {
          'type': 'input_dummy',
        },
        {
          'type': 'field_theorem_statement',
          'name': 'THEOREM_DECLARATION',
          'text': 'theorem_statement',
        },
        {
          'type': 'input_dummy',
        },
        {
          'type': 'input_statement',
          'name': 'LEMMA_PROOF',
          'check': 'tactic',
        },
        {
          'type': 'field_proof_status',
          'name': 'PROOF_STATUS',
          'target': 'LEMMA_PROOF',
        },
        {
          'type': 'input_dummy',
        },
      ],
      'inputsInline': false,
      'style': 'procedure_blocks',
      'tooltip': '',
      'helpUrl': '',
    },
  ]);
}

function defineProposition() {
  defineBlocksWithoutMarkers([
    {
      'type': 'prop_declaration',
      'message0': '%1 : %2',
      'args0': [
        {
          'type': 'field_monospace_input',
          'name': 'VARIABLE_DECL',
          'text': 'default',
        },
        {
          'type': 'field_monospace_input',
          'name': 'VARIABLE_DEF',
          'text': 'default',
        },
      ],
      'previousStatement': 'prop_declaration',
      'nextStatement': 'prop_declaration',
      'style': 'variable_blocks',
      'tooltip': '',
      'helpUrl': '',
    },
    {
      'type': 'prop',
      'message0': '%1',
      'args0': [
        {
          'type': 'field_monospace_input',
          'name': 'PROP_NAME',
          'text': 'h',
        },
      ],
      'output': 'proposition',
      'style': 'variable_blocks',
      'tooltip': '',
      'helpUrl': '',
    },
    {
      'type': 'prop_dynamic',
      'message0': '%1',
      'args0': [
        {
          'type': 'field_monospace_input',
          'name': 'PROP_NAME',
          'text': 'h',
        },
      ],
      'output': 'proposition',
      'style': 'variable_dynamic_blocks',
      'tooltip': '',
      'helpUrl': '',
    },
  ]);
}

function defineTactics() {
  defineBlocksWithoutMarkers([
    {
      'type': 'term_even_neg',
      'message0': 'EvenNeg',
      'output': 'proposition',
      'style': 'logic_blocks',
      'tooltip': 'The negative of an even integer is even.',
    },
    {
      'type': 'term_odd_neg',
      'message0': 'OddNeg',
      'output': 'proposition',
      'style': 'logic_blocks',
      'tooltip': 'The negative of an odd integer is odd.',
    },
    {
      'type': 'term_evens_sum',
      'message0': 'EvensSum',
      'output': 'proposition',
      'style': 'logic_blocks',
      'tooltip': 'The sum of two even integers is even.',
    },
    {
      'type': 'term_odd_plus_even',
      'message0': 'OddPlusEven',
      'output': 'proposition',
      'style': 'logic_blocks',
      'tooltip': 'An odd integer plus an even integer is odd.',
    },
    {
      'type': 'term_odd_plus_odd',
      'message0': 'OddPlusOdd',
      'output': 'proposition',
      'style': 'logic_blocks',
      'tooltip': 'The sum of two odd integers is even.',
    },
    {
      'type': 'term_even_mul',
      'message0': 'EvenMul',
      'output': 'proposition',
      'style': 'logic_blocks',
      'tooltip': 'An even integer times any integer is even.',
    },
    {
      'type': 'tactic_refl',
      'message0': 'rfl',
      'previousStatement': 'tactic',
      'nextStatement': 'tactic',
      'tooltip': 'rfl (reflexivity) proves goals whose two sides are definitionally equal.',
      'helpUrl': 'refl',
      'style': 'logic_blocks',
    },
    {
      'type': 'tactic_ring_step',
      'message0': 'ring',
      'previousStatement': 'tactic',
      'nextStatement': 'tactic',
      'tooltip': 'Normalize the left side of an equality. Finish the resulting equality with rfl. Generates ring_step.',
      'style': 'logic_blocks',
    },
    {
      'type': 'tactic_ring_nf',
      'message0': 'ring',
      'previousStatement': 'tactic',
      'nextStatement': 'tactic',
      'tooltip': 'ring_nf simplifies algebraic expressions.',
      'helpUrl': 'ring_nf',
      'style': 'logic_blocks',
    },
    {
      'type': 'tactic_simp',
      'message0': 'simp',
      'previousStatement': 'tactic',
      'nextStatement': 'tactic',
      'tooltip': 'simp simplifies using definitions and rewrite lemmas.',
      'helpUrl': 'simp',
      'style': 'logic_blocks',
    },
    {
      'type': 'tactic_conclude',
      'message0': 'conclude %1',
      'args0': [
        { 'type': 'input_dummy', 'name': 'CONTROLS' },
      ],
      'inputsInline': true,
      'previousStatement': 'tactic',
      'nextStatement': 'tactic',
      'tooltip': 'Auto-finisher. Add hints with +.',
      'helpUrl': 'conclude',
      'style': 'logic_blocks',
      'mutator': 'conclude_arg_buttons',
    },
    {
      'type': 'tactic_rewrite',
      'message0': 'rewrite %1 %2 %3',
      'args0': [
        {
          'type': 'field_dropdown',
          'name': 'DIRECTION_TYPE',
          'options': [['→', 'RIGHT'], ['←', 'LEFT']],
        },
        {
          'type': 'input_value',
          'name': 'REWRITE_SOURCE',
          'check': 'proposition',
        },
        {
          'type': 'input_dummy',
          'name': 'CONTROLS',
        },
      ],
      'inputsInline': true,
      'previousStatement': 'tactic',
      'nextStatement': 'tactic',
      'style': 'logic_blocks',
      'tooltip': 'rewrite',
      'helpUrl': 'rewrite',
      'mutator': 'rewrite_arg_buttons',
    },
    {
      'type': 'tactic_rewrite_at',
      'message0': 'rewrite %1 at %2',
      'previousStatement': 'tactic',
      'nextStatement': 'tactic',
      'args0': [
        {
          'type': 'input_value',
          'name': 'REWRITE_SOURCE',
          'check': 'proposition',
        },
        {
          'type': 'input_value',
          'name': 'REWRITE_TARGET',
          'check': 'proposition',
        },
      ],
      'inputsInline': false,
      'style': 'logic_blocks',
      'tooltip': 'rewrite_at',
      'helpUrl': 'rewrite_at',
    },
    {
      'type': 'tactic_choose',
      'message0': 'choose %1 %2 %3 using %4',
      'args0': [
        {
          'type': 'field_monospace_input',
          'name': 'CHOSEN_NAME',
          'text': 'x',
        },
        {
          'type': 'input_dummy',
          'name': 'CHOSEN_NAMES',
        },
        {
          'type': 'input_dummy',
          'name': 'CONTROLS',
        },
        {
          'type': 'input_value',
          'name': 'SOURCE',
          'check': 'proposition',
        },
      ],
      'inputsInline': true,
      'previousStatement': 'tactic',
      'nextStatement': 'tactic',
      'style': 'logic_blocks',
      'tooltip': 'choose',
      'helpUrl': 'choose',
      'mutator': 'choose_name_buttons',
    },
    {
      'type': 'tactic_sorry',
      'message0': 'sorry',
      'previousStatement': 'tactic',
      'colour': 330,
      'tooltip': 'hole in proof',
      'helpUrl': 'refl',
    },
    {
      'type': 'tactic_other',
      'message0': '%1',
      'args0': [
        {
          'type': 'field_monospace_input',
          'name': 'PROP_NAME',
          'text': 'h',
        },
      ],
      'nextStatement': 'tactic',
      'previousStatement': 'tactic',
      'colour': 110,
      'tooltip': 'other tactic',
      'helpUrl': 'other tactic',
    },
    {
      "type": "tactic_constructor",
      "tooltip": "",
      "helpUrl": "",
      "message0": "pair %1 %2 %3 %4 %5 %6",
      "args0": [
        {
          "type": "input_statement",
          "name": "BODY1"
        },
        {
          "type": "field_proof_status",
          "name": "STATUS_1",
          "target": "BODY1"
        },
        {
          "type": "input_dummy"
        },
        {
          "type": "input_statement",
          "name": "BODY2"
        },
        {
          "type": "field_proof_status",
          "name": "STATUS_2",
          "target": "BODY2"
        },
        {
          "type": "input_dummy"
        }
      ],
      'previousStatement': 'tactic',
      'nextStatement': 'tactic',
      "colour": 165
    },
    {
      "type": "tactic_show",
      "tooltip": "tactic_show",
      "helpUrl": "tactic_show",
      "message0": "show %1 by %2 %3 %4",
      "args0": [
        {
          "type": "input_value",
          "name": "GOAL"
        },
        {
          "type": "input_statement",
          "name": "PROOF"
        },
        {
          "type": "field_proof_status",
          "name": "PROOF_STATUS",
          "target": "PROOF"
        },
        {
          "type": "input_dummy"
        },
      ],
      "output": "proposition",
      "style": "text_blocks",
    },
    {
      "type": "tactic_at",
      "tooltip": "Apply a tactic at a hypothesis",
      "helpUrl": "tactic_at",
      "message0": "at %1 %2",
      "args0": [
        {
          "type": "input_value",
          "name": "HYP",
          "check": "proposition"
        },
        {
          "type": "input_statement",
          "name": "BODY",
          "check": "tactic"
        }
      ],
      "inputsInline": true,
      "previousStatement": "tactic",
      "nextStatement": "tactic",
      "style": "text_blocks"
    },
    {
      "type": "tactic_transform",
      "tooltip": "Rewrite the goal by proving X = Y",
      "helpUrl": "tactic_transform",
      "message0": "transform %1 to %2 %3 by %4 %5 %6",
      "args0": [
        {
          "type": "field_monospace_input",
          "name": "FROM",
          "text": "X"
        },
        {
          "type": "field_monospace_input",
          "name": "TO",
          "text": "Y"
        },
        {
          "type": "input_dummy"
        },
        {
          "type": "input_statement",
          "name": "PROOF",
          "check": "tactic"
        },
        {
          "type": "field_proof_status",
          "name": "PROOF_STATUS",
          "target": "PROOF"
        },
        {
          "type": "input_dummy"
        }
      ],
      "previousStatement": "tactic",
      "nextStatement": "tactic",
      "style": "logic_blocks"
    },
    {
      "type": "tactic_have",
      "tooltip": "Introduce a local lemma",
      "helpUrl": "have",
      "message0": "have %1 : %2 %3 by %4 %5 %6",
      "args0": [
        {
          "type": "field_monospace_input",
          "name": "NAME",
          "text": "h"
        },
        {
          "type": "field_monospace_input",
          "name": "TYPE",
          "text": "True"
        },
        {
          "type": "input_dummy"
        },
        {
          "type": "input_statement",
          "name": "PROOF",
          "check": "tactic"
        },
        {
          "type": "field_proof_status",
          "name": "PROOF_STATUS",
          "target": "PROOF"
        },
        {
          "type": "input_dummy"
        }
      ],
      "previousStatement": "tactic",
      "nextStatement": "tactic",
      "style": "procedure_blocks"
    },
    {
      "type": "tactic_conv",
      "tooltip": "Enter conv mode to rewrite a subexpression of the goal",
      "helpUrl": "conv",
      "message0": "%1 conv => %2 %3 %4 %5",
      "args0": [
        {
          "type": "field_goal_marker",
          "name": "GOAL_AT",
          "target": "BODY"
        },
        {
          "type": "input_dummy"
        },
        {
          "type": "input_statement",
          "name": "BODY",
          "check": "tactic"
        },
        {
          "type": "field_goal_marker",
          "name": "GOAL_AFTER",
          "target": "AFTER"
        },
        {
          "type": "input_dummy",
          "name": "AFTER_ROW"
        }
      ],
      "previousStatement": "tactic",
      "nextStatement": "tactic",
      "style": "logic_blocks"
    },
    {
      "type": "tactic_enter",
      "tooltip": "Navigate into a subexpression. Only valid inside a conv block.",
      "helpUrl": "conv",
      "message0": "enter %1",
      "args0": [
        {
          "type": "field_monospace_input",
          "name": "ENTER_PATH",
          "text": "[]"
        }
      ],
      "previousStatement": "tactic",
      "nextStatement": "tactic",
      "style": "logic_blocks"
    }
  ]);

  if (!blockly.Extensions.isRegistered('conclude_arg_buttons')) {
    blockly.Extensions.registerMutator(
      'conclude_arg_buttons',
      {
        saveExtraState: function(this: { extraArgCount_: number }) {
          return { argCount: this.extraArgCount_ };
        },
        loadExtraState: function(
          this: blockly.Block & { extraArgCount_: number },
          state: unknown,
        ) {
          const rawTarget =
            state && typeof state === 'object' && 'argCount' in state
              ? Number((state as { argCount?: number }).argCount ?? 0) : 0;
          const target = Number.isFinite(rawTarget) ? Math.max(0, Math.floor(rawTarget)) : 0;
          while (this.extraArgCount_ < target) {
            const i = this.extraArgCount_;
            this.appendValueInput(`ARG${i}`).setCheck('proposition');
            this.moveInputBefore(`ARG${i}`, 'CONTROLS');
            setDefaultPropShadow(this, `ARG${i}`);
            this.extraArgCount_++;
          }
          while (this.extraArgCount_ > target) {
            this.extraArgCount_--;
            this.removeInput(`ARG${this.extraArgCount_}`);
          }
        },
      },
      function(this: blockly.Block) {
        const self = this as blockly.Block & { extraArgCount_: number };
        self.extraArgCount_ = 0;
        self.getInput('CONTROLS')!
          .appendField(new blockly.FieldImage(PLUS_ICON_URI, 14, 14, '+', () => {
            const i = self.extraArgCount_;
            self.appendValueInput(`ARG${i}`).setCheck('proposition');
            self.moveInputBefore(`ARG${i}`, 'CONTROLS');
            setDefaultPropShadow(self, `ARG${i}`);
            self.extraArgCount_++;
          }), 'PLUS')
          .appendField(new blockly.FieldImage(MINUS_ICON_URI, 14, 14, '−', () => {
            if (self.extraArgCount_ > 0) {
              self.extraArgCount_--;
              self.removeInput(`ARG${self.extraArgCount_}`);
            }
          }), 'MINUS');
      },
    );
  }

  if (!blockly.Extensions.isRegistered('choose_name_buttons')) {
    const appendChosenField = (block: blockly.Block, index: number) =>
      block.getInput('CHOSEN_NAMES')!.appendField(new FieldMonospaceInput(index === 1 ? 'hx' : 'x'), `CHOSEN_NAME_${index}`);
    const removeChosenField = (block: blockly.Block, index: number) =>
      block.getInput('CHOSEN_NAMES')!.removeField(`CHOSEN_NAME_${index}`);

    blockly.Extensions.registerMutator(
      'choose_name_buttons',
      {
        saveExtraState: function(this: { extraArgCount_: number }) {
          return { argCount: this.extraArgCount_ };
        },
        loadExtraState: function(
          this: blockly.Block & { extraArgCount_: number },
          state: unknown,
        ) {
          const rawTarget =
            state && typeof state === 'object' && 'argCount' in state
              ? Number((state as { argCount?: number }).argCount ?? 0) : 0;
          const target = Number.isFinite(rawTarget) ? Math.max(0, Math.floor(rawTarget)) : 0;
          while (this.extraArgCount_ < target) {
            appendChosenField(this, this.extraArgCount_ + 1);
            this.extraArgCount_ += 1;
          }
          while (this.extraArgCount_ > target) {
            removeChosenField(this, this.extraArgCount_);
            this.extraArgCount_ -= 1;
          }
        },
      },
      function(this: blockly.Block) {
        const self = this as blockly.Block & { extraArgCount_: number };
        self.extraArgCount_ = 0;
        self.getInput('CONTROLS')!
          .appendField(new blockly.FieldImage(PLUS_ICON_URI, 14, 14, '+', () => {
            appendChosenField(self, self.extraArgCount_ + 1);
            self.extraArgCount_ += 1;
          }), 'PLUS')
          .appendField(new blockly.FieldImage(MINUS_ICON_URI, 14, 14, '−', () => {
            if (self.extraArgCount_ > 0) {
              removeChosenField(self, self.extraArgCount_);
              self.extraArgCount_ -= 1;
            }
          }), 'MINUS');
        appendChosenField(self, 1);
        self.extraArgCount_ = 1;
      },
    );
  }

  function appendRewriteArgInput(
    block: blockly.Block & { extraArgCount_: number },
    i: number,
  ) {
    block.appendValueInput(`REWRITE_SOURCE_${i}`)
      .appendField(
        new blockly.FieldDropdown([['→', 'RIGHT'], ['←', 'LEFT']]),
        `DIRECTION_TYPE_${i}`,
      )
      .setCheck('proposition');
    block.appendEndRowInput(`END_ROW_${i}`);
  }

  if (!blockly.Extensions.isRegistered('rewrite_arg_buttons')) {
    blockly.Extensions.registerMutator(
      'rewrite_arg_buttons',
      {
        saveExtraState: function(this: { extraArgCount_: number }) {
          return { argCount: this.extraArgCount_ };
        },
        loadExtraState: function(
          this: blockly.Block & { extraArgCount_: number },
          state: unknown,
        ) {
          const rawTarget =
            state && typeof state === 'object' && 'argCount' in state
              ? Number((state as { argCount?: number }).argCount ?? 0)
              : 0;
          const target = Number.isFinite(rawTarget)
            ? Math.max(0, Math.floor(rawTarget))
            : 0;
          while (this.extraArgCount_ < target) {
            const nextIndex = this.extraArgCount_ + 1;
            appendRewriteArgInput(this, nextIndex);
            this.extraArgCount_ = nextIndex;
          }
          while (this.extraArgCount_ > target) {
            this.removeInput(`END_ROW_${this.extraArgCount_}`);
            this.removeInput(`REWRITE_SOURCE_${this.extraArgCount_}`);
            this.extraArgCount_ -= 1;
          }
        },
      },
      function(this: blockly.Block) {
        const self = this as blockly.Block & { extraArgCount_: number };
        self.extraArgCount_ = 0;
        const plusBtn = new blockly.FieldImage(
          PLUS_ICON_URI, 14, 14, '+',
          () => {
            const nextIndex = self.extraArgCount_ + 1;
            appendRewriteArgInput(self, nextIndex);
            self.extraArgCount_ = nextIndex;
          },
        );
        const minusBtn = new blockly.FieldImage(
          MINUS_ICON_URI, 14, 14, '−',
          () => {
            if (self.extraArgCount_ > 0) {
              self.removeInput(`END_ROW_${self.extraArgCount_}`);
              self.removeInput(`REWRITE_SOURCE_${self.extraArgCount_}`);
              self.extraArgCount_ -= 1;
            }
          },
        );
        self.getInput('CONTROLS')!
          .appendField(plusBtn, 'PLUS')
          .appendField(minusBtn, 'MINUS');
        self.appendEndRowInput('END_ROW_BASE');
      },
    );
  }
}

function defineSpecialize() {
  defineBlocksWithoutMarkers([
    {
      'type': 'tactic_specialize',
      'message0': 'specialize %1 to %2 %3',
      'args0': [
        { 'type': 'input_value', 'name': 'HYP', 'check': 'proposition', 'align': 'LEFT' },
        { 'type': 'input_value', 'name': 'ARG', 'check': 'proposition', 'align': 'LEFT' },
        { 'type': 'input_dummy', 'name': 'CONTROLS' },
      ],
      'inputsInline': true,
      'previousStatement': 'tactic',
      'nextStatement': 'tactic',
      'style': 'logic_blocks',
      'tooltip': 'specialize',
      'helpUrl': 'specialize',
      'mutator': 'specialize_arg_buttons',
    },
  ]);

  if (!blockly.Extensions.isRegistered('specialize_arg_buttons')) {
    const MIXIN = {
      saveExtraState: function(this: { extraArgCount_: number }) {
        return { argCount: this.extraArgCount_ };
      },
      loadExtraState: function(
        this: blockly.Block & { extraArgCount_: number },
        state: unknown,
      ) {
        const rawTarget =
          state && typeof state === 'object' && 'argCount' in state
            ? Number((state as { argCount?: number }).argCount ?? 0)
            : 0;
        const target = Number.isFinite(rawTarget)
          ? Math.max(0, Math.floor(rawTarget))
          : 0;
        while (this.extraArgCount_ < target) {
          const nextIndex = this.extraArgCount_ + 1;
          this.appendValueInput(`ARG${nextIndex}`)
            .setCheck('proposition');
          this.moveInputBefore(`ARG${nextIndex}`, 'CONTROLS');
          this.extraArgCount_ = nextIndex;
        }
        while (this.extraArgCount_ > target) {
          this.removeInput(`ARG${this.extraArgCount_}`);
          this.extraArgCount_ -= 1;
        }
      },
    };

    blockly.Extensions.registerMutator(
      'specialize_arg_buttons',
      MIXIN,
      function(this: blockly.Block) {
        const self = this as blockly.Block & { extraArgCount_: number };
        self.extraArgCount_ = 0;
        const plusBtn = new blockly.FieldImage(
          PLUS_ICON_URI, 14, 14, '+',
          () => {
            const nextIndex = self.extraArgCount_ + 1;
            self.appendValueInput(`ARG${nextIndex}`)
              .setCheck('proposition');
            self.moveInputBefore(`ARG${nextIndex}`, 'CONTROLS');
            self.extraArgCount_ = nextIndex;
          },
        );
        const minusBtn = new blockly.FieldImage(
          MINUS_ICON_URI, 14, 14, '−',
          () => {
            if (self.extraArgCount_ > 0) {
              self.removeInput(`ARG${self.extraArgCount_}`);
              self.extraArgCount_ -= 1;
            }
          },
        );
        self.getInput('CONTROLS')!
          .appendField(plusBtn, 'PLUS')
          .appendField(minusBtn, 'MINUS');
      },
    );
  }
}

function defineCalc() {
  const REL_OPTIONS: [string, string][] = [['=', 'EQ'], ['≤', 'LEQ'], ['<', 'LT']];
  type CalcBlock = blockly.Block & { extraStepCount_: number; stepBubbleCounts_: number[] };

  function expressionDefault(block: blockly.Block, input: string, value: string) {
    block.getInput(input)!.connection!.setShadowState({ type: 'prop', fields: { PROP_NAME: value } });
  }

  function appendConcludeBubble(block: CalcBlock, stepIdx: number, bubbleIdx: number) {
    block.appendValueInput(`CONCLUDE_${stepIdx}_${bubbleIdx}`).setCheck('proposition');
    const anchor = stepIdx === 0 ? 'END_ROW_BASE' : `END_ROW_STEP_${stepIdx}`;
    block.moveInputBefore(`CONCLUDE_${stepIdx}_${bubbleIdx}`, anchor);
  }

  function removeConcludeBubble(block: CalcBlock, stepIdx: number, bubbleIdx: number) {
    block.removeInput(`CONCLUDE_${stepIdx}_${bubbleIdx}`);
  }

  function makeBubbleButtons(block: CalcBlock, stepIdx: number) {
    const plusBtn = new blockly.FieldImage(PLUS_ICON_URI, 14, 14, '+', () => {
      const next = block.stepBubbleCounts_[stepIdx] + 1;
      block.stepBubbleCounts_[stepIdx] = next;
      appendConcludeBubble(block, stepIdx, next);
    });
    const minusBtn = new blockly.FieldImage(MINUS_ICON_URI, 14, 14, '−', () => {
      if (block.stepBubbleCounts_[stepIdx] > 0) {
        removeConcludeBubble(block, stepIdx, block.stepBubbleCounts_[stepIdx]);
        block.stepBubbleCounts_[stepIdx] -= 1;
      }
    });
    return { plusBtn, minusBtn };
  }

  function appendCalcStep(block: CalcBlock, stepIdx: number, extraBubbles = 0) {
    block.appendDummyInput(`STEP_${stepIdx}`)
      .appendField(new blockly.FieldLabel('_'))
      .appendField(new blockly.FieldDropdown(REL_OPTIONS), `REL_${stepIdx}`);
    block.moveInputBefore(`STEP_${stepIdx}`, 'STEP_CONTROLS');
    block.appendValueInput(`RHS_${stepIdx}`).setCheck('proposition');
    block.moveInputBefore(`RHS_${stepIdx}`, 'STEP_CONTROLS');
    expressionDefault(block, `RHS_${stepIdx}`, 'b');
    const { plusBtn, minusBtn } = makeBubbleButtons(block, stepIdx);
    block.appendDummyInput(`BUBBLE_CONTROLS_${stepIdx}`)
      .appendField(new blockly.FieldLabel('using'))
      .appendField(plusBtn, `PLUS_BUBBLE_${stepIdx}`)
      .appendField(minusBtn, `MINUS_BUBBLE_${stepIdx}`);
    block.moveInputBefore(`BUBBLE_CONTROLS_${stepIdx}`, 'STEP_CONTROLS');
    block.appendValueInput(`CONCLUDE_${stepIdx}_0`).setCheck('proposition');
    block.moveInputBefore(`CONCLUDE_${stepIdx}_0`, 'STEP_CONTROLS');
    block.appendEndRowInput(`END_ROW_STEP_${stepIdx}`);
    block.moveInputBefore(`END_ROW_STEP_${stepIdx}`, 'STEP_CONTROLS');
    block.stepBubbleCounts_[stepIdx] = 0;
    for (let j = 1; j <= extraBubbles; j++) {
      appendConcludeBubble(block, stepIdx, j);
      block.stepBubbleCounts_[stepIdx] = j;
    }
  }

  function removeCalcStep(block: CalcBlock, stepIdx: number) {
    for (let j = block.stepBubbleCounts_[stepIdx]; j >= 1; j--) {
      removeConcludeBubble(block, stepIdx, j);
    }
    block.removeInput(`END_ROW_STEP_${stepIdx}`);
    block.removeInput(`CONCLUDE_${stepIdx}_0`);
    block.removeInput(`BUBBLE_CONTROLS_${stepIdx}`);
    block.removeInput(`RHS_${stepIdx}`);
    block.removeInput(`STEP_${stepIdx}`);
    block.stepBubbleCounts_.splice(stepIdx, 1);
  }

  defineBlocksWithoutMarkers([{
    'type': 'tactic_calc',
    'message0': 'calc %1 : %2 %3 %4 using %5 %6',
    'args0': [
      { 'type': 'field_monospace_input', 'name': 'NAME', 'text': 'h' },
      { 'type': 'input_value', 'name': 'LHS', 'check': 'proposition' },
      { 'type': 'field_dropdown', 'name': 'REL_0', 'options': REL_OPTIONS },
      { 'type': 'input_value', 'name': 'RHS_0', 'check': 'proposition' },
      { 'type': 'input_dummy', 'name': 'BUBBLE_CONTROLS_0' },
      { 'type': 'input_value', 'name': 'CONCLUDE_0_0', 'check': 'proposition' },
    ],
    'inputsInline': true,
    'previousStatement': 'tactic',
    'nextStatement': 'tactic',
    'style': 'procedure_blocks',
    'tooltip': 'have h := calc ...',
    'helpUrl': '',
    'mutator': 'calc_step_buttons',
  }]);

  if (!blockly.Extensions.isRegistered('calc_step_buttons')) {
    blockly.Extensions.registerMutator(
      'calc_step_buttons',
      {
        saveExtraState: function(this: CalcBlock) {
          return { bubbleCounts: [...this.stepBubbleCounts_] };
        },
        loadExtraState: function(this: CalcBlock, state: unknown) {
          const savedCounts: number[] =
            state && typeof state === 'object' && 'bubbleCounts' in state
              ? (state as { bubbleCounts: number[] }).bubbleCounts
              : [0];
          // Reconcile step 0 bubbles
          const target0 = Math.max(0, savedCounts[0] ?? 0);
          while (this.stepBubbleCounts_[0] < target0) {
            appendConcludeBubble(this, 0, this.stepBubbleCounts_[0] + 1);
            this.stepBubbleCounts_[0] += 1;
          }
          while (this.stepBubbleCounts_[0] > target0) {
            removeConcludeBubble(this, 0, this.stepBubbleCounts_[0]);
            this.stepBubbleCounts_[0] -= 1;
          }
          // Reconcile extra steps
          const targetStepCount = savedCounts.length - 1;
          while (this.extraStepCount_ > targetStepCount) {
            removeCalcStep(this, this.extraStepCount_);
            this.extraStepCount_ -= 1;
          }
          while (this.extraStepCount_ < targetStepCount) {
            const nextStep = this.extraStepCount_ + 1;
            appendCalcStep(this, nextStep, savedCounts[nextStep] ?? 0);
            this.extraStepCount_ = nextStep;
          }
        },
      },
      function(this: blockly.Block) {
        const self = this as CalcBlock;
        self.extraStepCount_ = 0;
        self.stepBubbleCounts_ = [0];
        expressionDefault(self, 'LHS', 'a');
        expressionDefault(self, 'RHS_0', 'b');
        const { plusBtn: plusBubble0, minusBtn: minusBubble0 } = makeBubbleButtons(self, 0);
        self.getInput('BUBBLE_CONTROLS_0')!
          .appendField(plusBubble0, 'PLUS_BUBBLE_0')
          .appendField(minusBubble0, 'MINUS_BUBBLE_0');
        self.appendEndRowInput('END_ROW_BASE');
        self.appendDummyInput('STEP_CONTROLS')
          .appendField(new blockly.FieldImage(PLUS_ICON_URI, 14, 14, '+', () => {
            const nextStep = self.extraStepCount_ + 1;
            appendCalcStep(self, nextStep);
            self.extraStepCount_ = nextStep;
          }), 'PLUS_STEP')
          .appendField(new blockly.FieldImage(MINUS_ICON_URI, 14, 14, '−', () => {
            if (self.extraStepCount_ > 0) {
              removeCalcStep(self, self.extraStepCount_);
              self.extraStepCount_ -= 1;
            }
          }), 'MINUS_STEP');
      },
    );
  }
}
