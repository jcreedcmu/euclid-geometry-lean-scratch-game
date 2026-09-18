# Interactive Euclidean constructions

Replace the game's Penrose picture with JSXGraph (MIT option). Lean remains the
authority for which objects and facts exist at the selected proof position.

## State and dependencies

Each level has an authored seed graph: free points with initial coordinates,
lines through points, circles with a center and through-point, constrained
points, and intersections. Helpers used only to realize given lines/circles
are invisible and cannot be selected as formal objects. Coordinates are visual
state, never Lean assumptions. Preserve free-point coordinates across proof
updates; keep dependent points dependent. An intersection cannot be dragged
independently of its parents.

Point, circle and line labels can be dragged independently, within 55 screen
pixels of their label anchor. Their offsets survive proof-driven scene updates and follow their objects
when the construction moves. Coordinate infoboxes are disabled.

Extend the graph using constructions in the connected proof, only when their
output objects are present in the selected Lean context. Resolve names against
that context; detached blocks and future proof steps must not add objects.
Undo/removal rebuilds the scene from the remaining context and proof. A level
change resets the scene. Retain the last checked scene on proof completion.

## Circle tool

Tools live in an extensible registry (`geometry/tools.ts`). Each entry declares
its block unlock, input prompts, availability test, proof requirements, and a
factory for a populated Blockly block. Circle and Line are initial entries.
Future tools such as Equilateral Triangle should use their proved construction
theorem, with the same proof checking and dependency registration rules. Line
construction follows the existing axiom, which does not require distinctness.

The tool is available only when Construct circle is unlocked and the current
Lean context contains a point-distinctness proof. Lean exports inequalities
structurally, in either orientation. Choose a center, then a through-point.
Reject the same point or a pair lacking a proof with “First prove A ≠ B”.
Never infer distinctness from screen positions. Valid selection prepares the
existing Construct circle block with all three inputs filled, and fresh circle
and fact names. Drag it into the proof using the existing Blockly drag bridge.
The circle becomes part of the checked scene after Lean accepts the block.
Cancel/Escape returns to movement mode. Tools are disabled during checking.

## Renderer and proof bridge

Use native JSXGraph dependencies for lines, circles and intersections.
Keep a separate serializable scene description so level authors can specify
dependencies without JSXGraph code. Record construction provenance from Blockly
and supplement it with the structured Lean incidence facts. Explicit seeds take
precedence over guesses. Unsupported objects should be reported rather than
drawn with invented constraints. Preserve side conditions in authored seeds and
side-selecting intersection constructions. Prevent known-distinct free points
from collapsing together. Keep scene updates local during dragging; they do not
trigger Lean evaluation.

The diagram accepts the selected context (including queried proof markers), the
workspace snapshot, level key, and allowed tools. It emits a construction-block request.
Blockly owns block creation, naming, undo and subsequent Lean evaluation.

## Adding a tool

1. Add/unlock its Lean-backed Blockly construction in the intended level.
2. Add a `GeometryTool` entry in `client/src/geometry/tools.ts`, specifying point
   prompts, formal prerequisites and the populated proof block.
3. Register its output dependencies in `buildScene` in `scene.ts`. Reuse existing
   node kinds when possible (an equilateral vertex is a two-circle intersection).
   For a new geometric primitive, add a node kind and its JSXGraph renderer.
4. Test missing prerequisites, generated block inputs, checked output, undo and
   parent motion. Do not expose the tool before its block is unlocked.

Circle and Line are implemented. Equilateral Triangle is an extension point,
not yet an unlocked tool. Single-shape gliders can be added as another node kind
when a level needs a freely movable point constrained to a line or circle.

## Verification

Check dependency resolution, reversed inequality proofs, absence of proofs,
detached/future blocks, undo, and circle/intersection movement. Type-check the
client, run relevant unit tests, and compile only the changed Lean RPC target.
Browser validation should cover circle selection, block dragging, moved parents,
and persistence through evaluation and completion.
