# Euclid Geometry Lean Scratch Game

This prototype combines Jason Reed's Lean Blockly game engine, André's
`synthetic_euclid_4`, and the ProofWidgets/Penrose Euclidean renderer. Blocks
emit ordinary Lean; Lean remains the authority, while the diagram shows one
sample realization of the recognized local context.

The first vertical slice is Euclid I.1. Its blocks construct two named circles,
derive their intersection, choose a named intersection point, prove two named
equal-radius facts, and finish the equilateral-triangle proof.

## Prerequisites

- Lean `v4.28.0` through `elan`
- Node `25.x` (see `.nvmrc`)
- npm

## Cached setup

The project is deliberately configured to use the Mathlib binary cache. Do not
build Mathlib from source.

```sh
nvm use
npm install
cd Projects/MathlibDemo
lake update
lake exe cache get
lake build MathlibDemo.Preamble
cd ../..
cd EuclidGame
lake update
lake exe cache get
lake build
cd ..
npm start
```

Open `http://localhost:8080` for the Vite development client. Its Lean backend
runs on port 3000. A production build and server can be started with:

```sh
npm run build
PORT=3000 npm run production
```

On macOS the server starts `lake serve` directly. The Bubblewrap isolation path
is retained for Linux production hosts.

## Verification

```sh
npm run typecheck
npm run test:unit
npm run build
cd EuclidGame && lake build
cd ../Projects/MathlibDemo && lake build MathlibDemo.Preamble
```

In the browser, press `Ctrl-Shift-D` to expose the developer controls. Open
Euclid I.1 level 2 and choose **See Solution**; Lean should report **Proof
complete!**.

## Where the pieces live

- `EuclidGame/`: game metadata, worlds, levels, and authored block solutions.
- `EuclidGeometry/`: the shared `Sym2`-based, order-independent student API.
- `client/src/blocks.ts`: the pedagogical geometry block definitions.
- `client/src/workspaceToLean.ts`: geometry-block to Lean compilation.
- `Projects/MathlibDemo/MathlibDemo/Preamble.lean`: RPC adapter that recognizes
  SyntheticEuclid4 objects and named relations in Lean's local context.
- `client/src/geometry/GeometryDiagram.tsx`: proof-state to Penrose Substance
  translation, named-fact list, and hover highlighting.
- `client/src/PenroseCanvas.tsx` and `client/src/geometry/penrose/`: adapted
  Apache-2.0 ProofWidgets v0.0.87 Penrose components and Euclidean programs.
- `docs/ARCHITECTURE.md`: data flow and extension points.
- `docs/UNORDERED_GEOMETRY.md`: symmetric relations and naming conventions.
- `docs/CURRICULUM.md`: current levels and the proposed teaching progression.

## Dependency pins

- Lean / Mathlib: `v4.28.0`
- `synthetic_euclid_4`: `4e20409da008849747314d734855ba4f745cd30a`
- ProofWidgets assets: `v0.0.87`
- Penrose core: `3.2.0`

The implementation began from `jcreedcmu/lean-blockly-test` commit
`973434be5fe013a35498d9d6567e2ad17a32ec52`.

## Status

This is a working vertical-slice prototype, not a finished Book I course. The
end-to-end construction/proof loop is implemented; future work is mainly more
geometry blocks, theorem adapters, levels, interaction polish, and richer
diagram selection. The Penrose dependency currently makes the production
JavaScript bundle large, so lazy-loading the visualization is a useful next
optimization.
