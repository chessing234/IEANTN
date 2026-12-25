/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.HelfgottTernary.v1.Conclusions
import Mathlib.Tactic.Linarith

/-!
# Examples: `HelfgottTernary.v1`

Subtract the estimates at 1 and T for the same primitive character.
The lower endpoint contributes its own conductor-dependent error.
-/

namespace HelfgottTernary.v1.Examples

open Real

private noncomputable def mainTerm (q : ℕ) (t : ℝ) :=
  t / (2 * π) * log (q * t / (2 * π * exp 1))

example (h : zero_count_3_95) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (T : ℝ) (ht : 1 ≤ T) :
    zeroCount χ T - zeroCount χ 1 ≤ mainTerm q T - mainTerm q 1 +
      0.15 * (log (q * T) + log q) + 6.778 := by
  have upper := (abs_le.mp (h q χ hp T ht)).2
  have lower := (abs_le.mp (h q χ hp 1 le_rfl)).1
  simp only [mul_one] at lower
  unfold mainTerm
  linarith

end HelfgottTernary.v1.Examples
