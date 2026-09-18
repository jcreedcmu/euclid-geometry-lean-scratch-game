import type { BlocklyState } from './Blockly.tsx';
import { studentFacingGeometryText } from './studentFacing';

// ── Public types ────────────────────────────────────────────────────

export type LevelPermission =
  | { t: 'allowTactic'; tacticName: string }
  | { t: 'allowAffordance'; affordance: 'rewrite' | 'apply' | 'use' | 'choose' }
  | { t: 'allowAllAffordances' };

export type TutorialAction =
  | { kind: 'openToolboxCategory'; category: string };

export type TutorialStep = {
  target: string;
  spotlightTarget?: string;
  title?: string;
  content: string;
  placement?: 'top' | 'right' | 'bottom' | 'left' | 'auto' | 'center';
  offset?: number;
  targetWaitTimeout?: number;
  skipScroll?: boolean;
  actions?: TutorialAction[];
  conditions?: TutorialCondition[];
  advanceDelayMs?: number;
};

export type TutorialBlockPattern = {
  type: string;
  fields?: Record<string, string>;
  inputs?: Record<string, TutorialBlockPattern>;
};

export type TutorialCondition =
  | {
      kind: 'workspaceHasBlock';
      block: TutorialBlockPattern;
      location?: 'any' | 'topLevel' | 'theoremProof';
    }
  | {
      kind: 'elementExists';
      selector: string;
      visible?: boolean;
    }
  | { kind: 'proofComplete' };

export type LevelDefinition = {
  /** Human-readable level title, e.g. "Archimedean Property". */
  name: string;
  /** Lean identifier for codegen. Used as the declaration name in
   *  `theorem <theoremName> <theoremStatement> := by ...`.
   *  Example: "Lecture3_1" or "ArchProp". */
  theoremName: string;
  /** The Lean declaration signature: binders + `: returnType`.
   *  Does NOT include the theorem keyword, name, or `:= by`.
   *  Example: "{ε : ℝ} (hε : 0 < ε) : ∃ (N : ℕ), 1 / ε < N" */
  theoremStatement: string;
  /** Label shown on the lemma block. If absent, defaults to
   *  "theorem <theoremName>".
   *  Example: "Example", or "theorem ArchProp". */
  theoremBlockLabel?: string;
  /** Optional display-only replacement for the formal theorem signature.
   *  An empty string hides the signature while preserving it for codegen. */
  theoremDisplay?: string;
  /** Non-Prop binders for structured display. Example: "{ε : ℝ}" */
  objects?: string;
  /** Prop binders for structured display. Example: "(hε : 0 < ε)" */
  assumptions?: string;
  /** Target type for structured display.
   *  Example: "∃ (N : ℕ), 1 / ε < N" */
  goal?: string;
  permissions?: LevelPermission[];
  /** The level's number within its world (the `N` in `level__<World>__<N>`).
   *  Used to look up the authored block solution. */
  levelNumber?: number;
  /** Markdown introduction shown before the level. */
  introduction?: string;
  /** Markdown conclusion shown after completing the level. */
  conclusion?: string;
  tutorial?: TutorialStep[];
};

/** Extract the list of allowed block types from permissions, or undefined if unrestricted. */
export function getAllowedBlocks(permissions?: LevelPermission[]): string[] | undefined {
  if (!permissions) return undefined;
  return permissions
    .filter((p): p is Extract<LevelPermission, { t: 'allowTactic' }> => p.t === 'allowTactic')
    .map(p => p.tacticName);
}

/** Extract the set of allowed affordances from permissions, or undefined if unrestricted. */
export function getAllowedAffordances(permissions?: LevelPermission[]): Set<string> | undefined {
  if (!permissions) return undefined;
  const affordances = new Set<string>();
  for (const p of permissions) {
    if (p.t === 'allowAllAffordances') return undefined;
    if (p.t === 'allowAffordance') affordances.add(p.affordance);
  }
  return affordances;
}

export type World = {
  id: string;
  name: string;
  description?: string;
  levels: LevelDefinition[];
  dependsOn: string[];
};

export type GameData = {
  worlds: World[];
};

export type NavigationState =
  | { kind: 'worldOverview' }
  | { kind: 'playing'; worldId: string; levelIndex: number };

// ── Blockly state helper ────────────────────────────────────────────

/** Build a BlocklyState from a level's abstract theorem data. Called at
 * the point of consumption (workspace init / reset), not at data load time. */
export function makeLevelState(level: LevelDefinition): BlocklyState {
  return {
    blocks: {
      languageVersion: 0,
      blocks: [{
        type: 'lemma',
        id: `lemma-${level.theoremName}`,
        x: 61, y: 61,
        fields: {
          THEOREM_BLOCK_LABEL: level.theoremBlockLabel ?? `theorem ${level.theoremName}`,
          THEOREM_NAME: level.theoremName,
          THEOREM_DECLARATION: level.theoremStatement,
        },
      }],
    },
  };
}

/** Render the decomposed-signature sections with the label on its own
 * line and the content indented below it:
 *
 *     Objects:
 *       (x : ℝ)
 *     Assumptions:
 *       (h : x = x)
 *     Goal:
 *       x^2 - 1 = …
 *
 * Returns undefined if the level supplied none of the three sections.
 */
export function formatDisplay(level: LevelDefinition): string | undefined {
  if (level.theoremDisplay !== undefined) return level.theoremDisplay;
  if (!level.objects && !level.assumptions && !level.goal) return undefined;
  const lines: string[] = [];
  if (level.objects)     lines.push('Objects:',     `  ${studentFacingGeometryText(level.objects)}`);
  if (level.assumptions) lines.push('Assumptions:', `  ${studentFacingGeometryText(level.assumptions)}`);
  if (level.goal)        lines.push('Goal:',        `  ${studentFacingGeometryText(level.goal)}`);
  return lines.join('\n');
}

// ── Load levels from JSON emitted by MakeGame ─────────────────────
//
// Vite's `import.meta.glob` with `eager: true` resolves at build time
// into a synchronous map of path → module.

const jsonLevelModules = import.meta.glob<LevelDefinition & { index?: number }>(
  '../../EuclidGame/.lake/gamedata/level__*__*.json',
  { eager: true },
);

// Authored block solutions, one Blockly workspace per level, keyed by file
// name "<World>__<N>" to match the emitted `level__<World>__<N>.json` ids.
const solutionModules = import.meta.glob<{ default: BlocklyState }>(
  '../../EuclidGame/solutions/**/*.json',
  { eager: true },
);
const solutionsByKey: Record<string, BlocklyState> = {};
for (const [path, mod] of Object.entries(solutionModules)) {
  const match = path.match(/([^/]+)\.json$/);
  if (match && mod) solutionsByKey[match[1]] = mod.default ?? (mod as unknown as BlocklyState);
}

/** The authored block solution for a level, or undefined if none exists. */
export function getSolution(worldId: string, levelNumber: number): BlocklyState | undefined {
  return solutionsByKey[`${worldId}__${levelNumber}`];
}

// Tutorial files export { worldId, levelIndex, default: TutorialStep[] }.
const tutorialModules = import.meta.glob<{
  default: TutorialStep[];
  worldId: string;
  levelIndex: number;
}>(
  './levels/*/*_tutorial.ts',
  { eager: true },
);

// Build tutorial lookup keyed by "worldId/levelIndex".
const tutorialLookup: Record<string, TutorialStep[]> = {};
for (const [, mod] of Object.entries(tutorialModules)) {
  if (mod.default && mod.worldId != null && mod.levelIndex != null)
    tutorialLookup[`${mod.worldId}/${mod.levelIndex}`] = mod.default;
}

// Group JSON levels by world, sorted by index.
const levelsByWorld: Record<string, LevelDefinition[]> = {};
const useOnlyPermissions: LevelPermission[] = [
  { t: 'allowTactic', tacticName: 'tactic_use' },
  { t: 'allowAffordance', affordance: 'use' },
];
const centerInsideUnlocks = [
  'tactic_apply',
  'euclid_dist_self',
  'euclid_dist_pos',
  'tactic_calc',
  'euclid_inside_dist',
  'euclid_radius_pos',
] as const;
const intersectingCirclesUnlocks = [
  'tactic_use',
  'euclid_construct_circle',
  'euclid_intersection_rule',
  'euclid_construct_line',
  'tactic_choose',
  'euclid_centers_line',
  'euclid_same_side',
  'euclid_off_line_same_side',
  'euclid_point_off_line',
  'euclid_intersection_same_side',
  'euclid_opposite_sides',
  'euclid_point_opposite_side',
  'euclid_opposite_same_side',
] as const;

function permissionsForBlocks(blocks: readonly string[], choose = false): LevelPermission[] {
  const apply = blocks.includes('tactic_apply');
  return [
    ...blocks.map(tacticName => ({ t: 'allowTactic' as const, tacticName })),
    ...(blocks.includes('euclid_dist_pos') ? [{ t: 'allowTactic' as const, tacticName: 'euclid_distance' }] : []),
    ...(blocks.includes('tactic_calc') ? [{ t: 'allowTactic' as const, tacticName: 'term_zero' }] : []),
    ...(blocks.includes('tactic_use') ? [{ t: 'allowAffordance' as const, affordance: 'use' as const }] : []),
    ...(apply ? [{ t: 'allowAffordance' as const, affordance: 'apply' as const }] : []),
    ...(choose ? [{ t: 'allowAffordance' as const, affordance: 'choose' as const }] : []),
  ];
}
const euclidBossPermissions: LevelPermission[] = [
  { t: 'allowTactic', tacticName: 'euclid_construct_circle' },
  { t: 'allowTactic', tacticName: 'euclid_center_inside' },
  { t: 'allowTactic', tacticName: 'euclid_circle_intersection' },
  { t: 'allowTactic', tacticName: 'euclid_choose_triangle_vertex' },
  { t: 'allowTactic', tacticName: 'euclid_equal_radii' },
  { t: 'allowTactic', tacticName: 'euclid_finish_equilateral' },
  { t: 'allowTactic', tacticName: 'tactic_use' },
  { t: 'allowAffordance', affordance: 'use' },
  { t: 'allowAffordance', affordance: 'apply' },
];

function curriculumPermissions(worldId: string, levelNumber: number): LevelPermission[] {
  if (worldId === 'EuclidI1') return euclidBossPermissions;
  if (worldId === 'CenterInside') {
    // Level 4 introduces calc to chain the distance facts. The boss adds nothing.
    const unlockedCount = Math.min(levelNumber, centerInsideUnlocks.length);
    return permissionsForBlocks(centerInsideUnlocks.slice(0, unlockedCount));
  }
  if (worldId === 'IntersectingCircles') {
    const worldUnlockCount = Math.min(levelNumber, intersectingCirclesUnlocks.length);
    return permissionsForBlocks(
      [...centerInsideUnlocks, ...intersectingCirclesUnlocks.slice(0, worldUnlockCount)],
      levelNumber >= 5,
    );
  }
  return useOnlyPermissions;
}
for (const [path, data] of Object.entries(jsonLevelModules)) {
  const match = path.match(/level__([^_]+)__(\d+)\.json$/);
  if (!match || !data) continue;
  const worldId = match[1];
  const levelIdx = parseInt(match[2], 10);
  const displayOverride = worldId === 'EuclidI1' && levelIdx === 1
    ? {
        theoremBlockLabel: 'Prop I.1: Construct an equilateral triangle',
        theoremDisplay: '',
        introduction: 'Construct the two circles, prove that they intersect, choose a common point C, prove AC = AB and BC = BA from the radii, and conclude that ABC is equilateral.',
        conclusion: 'The common point C lies on both circles. Their radii give AC = AB and BC = BA, so ABC is equilateral.',
      }
    : {};
  if (!levelsByWorld[worldId])
    levelsByWorld[worldId] = [];
  levelsByWorld[worldId].push({
    ...data,
    ...displayOverride,
    permissions: curriculumPermissions(worldId, levelIdx),
    levelNumber: levelIdx,
  });
}
for (const worldId of Object.keys(levelsByWorld)) {
  levelsByWorld[worldId].sort((a, b) => (a.levelNumber ?? 0) - (b.levelNumber ?? 0));
  // Attach tutorials by index.
  for (let i = 0; i < levelsByWorld[worldId].length; i++) {
    const tut = tutorialLookup[`${worldId}/${i}`];
    if (tut) levelsByWorld[worldId][i].tutorial = tut;
  }
}

function levelsFor(worldId: string): LevelDefinition[] {
  return levelsByWorld[worldId] ?? [];
}

// Development fallback: the browser can expose the redesigned curriculum
// before MakeGame is next run. Generated level JSON takes precedence once it
// exists, so these entries cannot drift at runtime after regeneration.
function authoredLevel(
  worldId: string,
  levelNumber: number,
  name: string,
  theoremStatement: string,
  objects: string,
  assumptions: string,
  goal: string,
  introduction: string,
): LevelDefinition {
  return {
    name,
    theoremName: `${worldId}_${levelNumber}`,
    theoremStatement,
    objects,
    assumptions,
    goal,
    introduction,
    levelNumber,
    permissions: curriculumPermissions(worldId, levelNumber),
  };
}

const centerInsideFallback: LevelDefinition[] = [
  authoredLevel('CenterInside', 1, 'Apply a given fact', '[IncidenceGeometry] (P : Point) (h : distance {P, P}ᵤ = 0) : distance {P, P}ᵤ = 0', '(P : Point)', '(h : distance {P, P}ᵤ = 0)', 'distance {P, P}ᵤ = 0', 'When a fact is exactly the goal, finish by applying it.'),
  authoredLevel('CenterInside', 2, 'Distance to oneself', '[IncidenceGeometry] (P : Point) : distance {P, P}ᵤ = 0', '(P : Point)', '', 'distance {P, P}ᵤ = 0', 'Make self-distance into a named fact, then apply it.'),
  authoredLevel('CenterInside', 3, 'Distinct points have positive distance', '[IncidenceGeometry] (P Q : Point) (hPQ : P ≠ Q) : 0 < distance {P, Q}ᵤ', '(P Q : Point)', '(hPQ : P ≠ Q)', '0 < distance {P, Q}ᵤ', 'Distinct points are separated by a positive distance.'),
  authoredLevel('CenterInside', 4, 'Compare two distances', '[IncidenceGeometry] (A B : Point) (hAB : A ≠ B) : distance {A, A}ᵤ < distance {A, B}ᵤ', '(A B : Point)', '(hAB : A ≠ B)', 'distance {A, A}ᵤ < distance {A, B}ᵤ', 'Combine distance to oneself with positivity for distinct points.'),
  authoredLevel('CenterInside', 5, 'Closer than the radius', '[IncidenceGeometry] (A B C : Point) (α : Circle) (hAα : CenterCircle A α) (hBα : OnCircle B α) (hC : distance {A, C}ᵤ < distance {A, B}ᵤ) : InCircle C α', '(A B C : Point) (α : Circle)', '(hAα : CenterCircle A α) (hBα : OnCircle B α) (hC : distance {A, C}ᵤ < distance {A, B}ᵤ)', 'InCircle C α', 'A point closer to the center than the radius is inside.'),
  authoredLevel('CenterInside', 6, 'Radii are positive', '[IncidenceGeometry] (A B : Point) (α : Circle) (hAα : CenterCircle A α) (hBα : OnCircle B α) : 0 < distance {A, B}ᵤ', '(A B : Point) (α : Circle)', '(hAα : CenterCircle A α) (hBα : OnCircle B α)', '0 < distance {A, B}ᵤ', 'Every circle has positive radius.'),
  authoredLevel('CenterInside', 7, 'Big Boss: The center is inside', '[IncidenceGeometry] (A B : Point) (α : Circle) (hAα : CenterCircle A α) (hBα : OnCircle B α) : InCircle A α', '(A B : Point) (α : Circle)', '(hAα : CenterCircle A α) (hBα : OnCircle B α)', 'InCircle A α', 'Combine the rules from this world; no new material is introduced.'),
];

const intersectingCirclesFallback: LevelDefinition[] = [
  authoredLevel('IntersectingCircles', 1, 'Use a given circle', '[IncidenceGeometry] (A B : Point) (α : Circle) (hAα : CenterCircle A α) (hBα : OnCircle B α) : ∃ β, CenterCircle A β ∧ OnCircle B β', '(A B : Point) (α : Circle)', '(hAα : CenterCircle A α) (hBα : OnCircle B α)', '∃ β, CenterCircle A β ∧ OnCircle B β', 'When the requested circle is already in the context, choose it with `use`.'),
  authoredLevel('IntersectingCircles', 2, 'Construct a circle', '[IncidenceGeometry] (A B : Point) (hAB : A ≠ B) : ∃ α, CenterCircle A α ∧ OnCircle B α', '(A B : Point)', '(hAB : A ≠ B)', '∃ α, CenterCircle A α ∧ OnCircle B α', 'Two distinct points determine a genuine circle.'),
  authoredLevel('IntersectingCircles', 3, 'Recognize circle intersection', '[IncidenceGeometry] (A B : Point) (α β : Circle) (hBα : OnCircle B α) (hAβ : OnCircle A β) (hAin : InCircle A α) (hBin : InCircle B β) : CirclesInter α β', '(A B : Point) (α β : Circle)', '(hBα : OnCircle B α) (hAβ : OnCircle A β) (hAin : InCircle A α) (hBin : InCircle B β)', 'CirclesInter α β', 'Reciprocal inside/on-circle witnesses show that circles intersect.'),
  authoredLevel('IntersectingCircles', 4, 'Construct a line', '[IncidenceGeometry] (A B : Point) : ∃ L, OnLine A L ∧ OnLine B L', '(A B : Point)', '', '∃ L, OnLine A L ∧ OnLine B L', 'Construct a line through two points.'),
  authoredLevel('IntersectingCircles', 5, 'Unpack a construction', '[IncidenceGeometry] (A B : Point) : ∃ L, OnLine A L ∧ OnLine B L', '(A B : Point)', '', '∃ L, OnLine A L ∧ OnLine B L', 'Use `choose` to unpack an existential construction.'),
  authoredLevel('IntersectingCircles', 6, 'The centers line', '[IncidenceGeometry] (A B : Point) (α β : Circle) (hAB : A ≠ B) (hAα : CenterCircle A α) (hBβ : CenterCircle B β) : ∃ L, CentersLine L α β', '(A B : Point) (α β : Circle)', '(hAB : A ≠ B) (hAα : CenterCircle A α) (hBβ : CenterCircle B β)', '∃ L, CentersLine L α β', 'Package the line through the distinct centers.'),
  authoredLevel('IntersectingCircles', 7, 'Same side of a line', '[IncidenceGeometry] (P Q : Point) (L : Line) (hPQ : SameSide P Q L) : SameSide P Q L', '(P Q : Point) (L : Line)', '(hPQ : SameSide P Q L)', 'SameSide P Q L', 'SameSide is strict: neither point lies on the line.'),
  authoredLevel('IntersectingCircles', 8, 'Same-side points are off the line', '[IncidenceGeometry] (P Q : Point) (L : Line) (hPQ : SameSide P Q L) : ¬OnLine P L', '(P Q : Point) (L : Line)', '(hPQ : SameSide P Q L)', '¬OnLine P L', 'A strictly same-side point cannot lie on the line.'),
  authoredLevel('IntersectingCircles', 9, 'Choose a point off a line', '[IncidenceGeometry] (L : Line) : ∃ P, ¬OnLine P L', '(L : Line)', '', '∃ P, ¬OnLine P L', 'Every line has a point away from it.'),
  authoredLevel('IntersectingCircles', 10, 'Choose an intersection on one side', '[IncidenceGeometry] (P : Point) (L : Line) (α β : Circle) (hCenters : CentersLine L α β) (hP : ¬OnLine P L) (hαβ : CirclesInter α β) : ∃ C, OnCircle C α ∧ OnCircle C β ∧ SameSide C P L', '(P : Point) (L : Line) (α β : Circle)', '(hCenters : CentersLine L α β) (hP : ¬OnLine P L) (hαβ : CirclesInter α β)', '∃ C, OnCircle C α ∧ OnCircle C β ∧ SameSide C P L', 'Choose the common point on a specified side.'),
  authoredLevel('IntersectingCircles', 11, 'Opposite sides', '[IncidenceGeometry] (P Q : Point) (L : Line) (hPQ : OppositeSides P Q L) : ¬OnLine P L ∧ ¬OnLine Q L', '(P Q : Point) (L : Line)', '(hPQ : OppositeSides P Q L)', '¬OnLine P L ∧ ¬OnLine Q L', 'Unpack the strict opposite-side relation.'),
  authoredLevel('IntersectingCircles', 12, 'Choose the opposite side', '[IncidenceGeometry] (P : Point) (L : Line) (hP : ¬OnLine P L) : ∃ Q, OppositeSides P Q L', '(P : Point) (L : Line)', '(hP : ¬OnLine P L)', '∃ Q, OppositeSides P Q L', 'Construct a point strictly on the opposite side.'),
  authoredLevel('IntersectingCircles', 13, 'Move within one side', '[IncidenceGeometry] (P Q R : Point) (L : Line) (hPQ : OppositeSides P Q L) (hRQ : SameSide R Q L) : OppositeSides P R L', '(P Q R : Point) (L : Line)', '(hPQ : OppositeSides P Q L) (hRQ : SameSide R Q L)', 'OppositeSides P R L', 'Move the second point within its side.'),
  authoredLevel('IntersectingCircles', 14, 'Big Boss: The two opposite intersections', '[IncidenceGeometry] (L : Line) (α β : Circle) (hCenters : CentersLine L α β) (hαβ : CirclesInter α β) : ∃ C D, OnCircle C α ∧ OnCircle C β ∧ OnCircle D α ∧ OnCircle D β ∧ OppositeSides C D L', '(L : Line) (α β : Circle)', '(hCenters : CentersLine L α β) (hαβ : CirclesInter α β)', '∃ C D, OnCircle C α ∧ OnCircle C β ∧ OnCircle D α ∧ OnCircle D β ∧ OppositeSides C D L', 'Combine the world’s constructions to choose opposite common points.'),
];

// ── World list ─────────────────────────────────────────────────────
//
// Source files define the same graph; these fallbacks keep it visible before
// the next permitted MakeGame regeneration.

const redesignedWorlds: World[] = [
  {
    id: 'CenterInside',
    name: 'The Center Is Inside',
    levels: levelsFor('CenterInside').length ? levelsFor('CenterInside') : centerInsideFallback,
    dependsOn: [],
  },
  {
    id: 'IntersectingCircles',
    name: 'Intersecting Circles',
    levels: levelsFor('IntersectingCircles').length
      ? levelsFor('IntersectingCircles')
      : intersectingCirclesFallback,
    dependsOn: ['CenterInside'],
  },
  {
    id: 'EuclidI1',
    name: 'Euclid I.1',
    levels: levelsFor('EuclidI1'),
    dependsOn: ['IntersectingCircles'],
  },
];

export const gameData: GameData = { worlds: redesignedWorlds };

// ── Navigation helpers (unchanged) ──────────────────────────────────

export function parseHash(hash: string): NavigationState {
  const match = hash.match(/^#([^/]+)\/(\d+)$/);
  if (match) {
    const worldId = match[1];
    const levelIndex = parseInt(match[2], 10);
    const world = gameData.worlds.find(w => w.id === worldId);
    if (world && levelIndex >= 0 && levelIndex < world.levels.length) {
      return { kind: 'playing', worldId, levelIndex };
    }
  }
  return { kind: 'worldOverview' };
}

export function navToHash(nav: NavigationState): string {
  if (nav.kind === 'playing') return `#${nav.worldId}/${nav.levelIndex}`;
  return '#';
}

/** Topological sort of worlds into rows for DAG layout. */
export function getWorldRows(worlds: World[]): World[][] {
  const worldMap = new Map(worlds.map(w => [w.id, w]));
  const depths = new Map<string, number>();

  function getDepth(id: string): number {
    if (depths.has(id)) return depths.get(id)!;
    const world = worldMap.get(id);
    if (!world || world.dependsOn.length === 0) {
      depths.set(id, 0);
      return 0;
    }
    const maxParent = Math.max(...world.dependsOn.map(getDepth));
    const depth = maxParent + 1;
    depths.set(id, depth);
    return depth;
  }

  worlds.forEach(w => getDepth(w.id));

  const maxDepth = Math.max(...Array.from(depths.values()), 0);
  const rows: World[][] = Array.from({ length: maxDepth + 1 }, () => []);
  worlds.forEach(w => rows[depths.get(w.id)!].push(w));
  return rows;
}
