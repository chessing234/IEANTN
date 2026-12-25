/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.Rosser1941.v1.Conclusions
import Mathlib.Tactic.Linarith

/-!
# Examples: `Rosser1941.v1`

Use opposite sides of Theorem 19 at the two heights. The 7/8 terms cancel,
while the strict errors at the endpoints add.
-/

namespace Rosser1941.v1.Examples

open IEANTN Real

private noncomputable def mainTerm (t : ℝ) :=
  t / (2 * π) * log (t / (2 * π)) - t / (2 * π)

private noncomputable def err (t : ℝ) :=
  0.137 * log t + 0.443 * log (log t) + 1.588

example (h : theorem_19) (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    zetaZeroesSum Set.univ (Set.Ioc 0 b) (fun _ ↦ (1 : ℝ)) -
      zetaZeroesSum Set.univ (Set.Ioc 0 a) (fun _ ↦ (1 : ℝ)) <
      mainTerm b - mainTerm a + err a + err b := by
  have lower := (abs_lt.mp (h a ha)).1
  have upper := (abs_lt.mp (h b (ha.trans hab))).2
  unfold mainTerm err
  linarith

end Rosser1941.v1.Examples
