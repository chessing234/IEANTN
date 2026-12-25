/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.Trudgian2016.v1.Conclusions
import Mathlib.Tactic.Linarith

/-!
# Examples: `Trudgian2016.v1`

Clear the denominator using the threshold 149. This checks the normalization
of Eθ as well as the positions of the exponent and scale parameters.
-/

namespace Trudgian2016.v1.Examples

open IEANTN

example (h : theorem_1_theta) (x : ℝ) (hx : 149 ≤ x) :
    |Chebyshev.theta x - x| ≤
      admissibleBound (Real.sqrt (8 / (17 * Real.pi))) (1 / 4) 1 (1291 / 200) x * x := by
  have hp : 0 < x := by linarith
  exact (div_le_iff₀ hp).mp (h x hx)

end Trudgian2016.v1.Examples
