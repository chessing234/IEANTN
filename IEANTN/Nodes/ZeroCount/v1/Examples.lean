/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.ZeroCount.v1.Conclusions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Examples: `ZeroCount.v1`

Compare the closed count at 280 with a later count. Using the strict
small-range bound at the join saves a logarithmic error term.
-/

namespace ZeroCount.v1.Examples

example (hs : rvm_error_small) (hg : rvm_error_bound) (T : ℝ) (ht : 280 ≤ T) :
    |(zetaNClosed T - zetaNClosed 280) - (rvmMain T - rvmMain 280)| <
      (1 / 5) * Real.log T + 3 := by
  obtain ⟨la, ua⟩ := abs_lt.mp (hs 280 (by norm_num) le_rfl)
  obtain ⟨lb, ub⟩ := abs_le.mp (hg T (by linarith))
  apply abs_lt.mpr
  constructor <;> linarith

end ZeroCount.v1.Examples
