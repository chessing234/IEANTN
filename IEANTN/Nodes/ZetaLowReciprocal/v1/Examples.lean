/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.ZetaLowReciprocal.v1.Conclusions

/-!
# Examples: `ZetaLowReciprocal.v1`

Keep nonnegativity of the integer orders explicit. The summability clause
then lets us compare each contribution with the strict total budget.
-/

namespace ZetaLowReciprocal.v1.Examples

open IEANTN

example (h : reciprocal_sum_lt)
    (hn : ∀ z : zetaZeroesIn Set.univ (Set.Ioc (0 : ℝ) 1000), 0 ≤ (zetaOrder z : ℝ))
    (ρ : zetaZeroesIn Set.univ (Set.Ioc (0 : ℝ) 1000)) :
    (1 / (ρ : ℂ).im) * (zetaOrder ρ : ℝ) < 2.03 := by
  have hs : Summable (fun z : zetaZeroesIn Set.univ (Set.Ioc (0 : ℝ) 1000) =>
      (1 / (z : ℂ).im) * (zetaOrder z : ℝ)) := h.1
  refine lt_of_le_of_lt (hs.le_tsum ρ ?_) h.2
  intro z
  exact mul_nonneg (one_div_nonneg.mpr z.property.2.1.1.le) (hn z)

end ZetaLowReciprocal.v1.Examples
