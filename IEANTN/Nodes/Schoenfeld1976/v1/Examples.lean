/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.Schoenfeld1976.v1.Conclusions
import Mathlib.Tactic.Linarith

/-!
# Examples: `Schoenfeld1976.v1`

Combine the comparison with the lower θ estimate to bound the gap.
Both uses of Theorem 11 rely on the same finite RH hypothesis.
-/

namespace Schoenfeld1976.v1.Examples

example (hu : psi_upper_theorem_11) (ht : theta_theorem_11)
    (hr : IEANTN.RiemannHypothesisUpTo 1894438.5122) (x : ℝ) (hx : 101 ≤ x) :
    0 ≤ Chebyshev.psi x - Chebyshev.theta x ∧
      Chebyshev.psi x - Chebyshev.theta x < 2 * x * epsilon0 x := by
  obtain ⟨hcomp, hupper⟩ := hu hr x (by linarith)
  have hlower := (abs_lt.mp (ht hr x hx)).1
  constructor <;> linarith

end Schoenfeld1976.v1.Examples
