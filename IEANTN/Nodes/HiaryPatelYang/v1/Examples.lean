/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.HiaryPatelYang.v1.Conclusions
import IEANTN.Nodes.Hiary2016.v1.Conclusions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Examples: `HiaryPatelYang.v1`

The two estimates have the same domain. Use nonnegativity of the common
factor to recover the earlier coefficient and track the improvement.
-/

namespace HiaryPatelYang.v1.Examples

example (h : zeta_half_line_bound) (t : ℝ) (ht : 3 ≤ t) :
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ +
      0.152 * t ^ ((1 : ℝ) / 6) * Real.log t ≤
      0.77 * t ^ ((1 : ℝ) / 6) * Real.log t := by
  linarith [h t ht]

example (h : zeta_half_line_bound) : Hiary2016.v1.zeta_half_line_bound := by
  intro t ht
  have hp : 0 ≤ t ^ ((1 : ℝ) / 6) := Real.rpow_nonneg (by linarith) _
  have hl : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  exact (h t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) hp) hl)

end HiaryPatelYang.v1.Examples
