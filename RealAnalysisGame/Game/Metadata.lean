import LeanBlocksGame

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases

/-! Use this file for imports and definitions shared across all levels.

Mirrors the Mathlib imports upstream RealAnalysisGame keeps in its own
`Metadata.lean` so imported levels see the same global vocabulary (e.g. the
`⌈·⌉₊` natural-number ceiling notation). The upstream `import GameServer` is
replaced by `import LeanBlocksGame` (the gameserver fork this repo runs). -/
