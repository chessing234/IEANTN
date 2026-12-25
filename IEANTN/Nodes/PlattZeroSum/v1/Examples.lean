/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.PlattZeroSum.v1.Conclusions
import Mathlib.Tactic.Linarith

/-!
# Examples: `PlattZeroSum.v1`

The factor of two in the recorded estimate accounts for both signs.
Deduct an already accounted contribution from the one-sided budget.
-/

namespace PlattZeroSum.v1.Examples

open IEANTN

example (h : inv_ordinate_sum_le) (low tail : ℝ)
    (hsplit : low + tail =
      zetaZeroesSum Set.univ (Set.Ioc 0 20000) (fun ρ : ℂ ↦ 1 / ρ.im)) :
    tail ≤ 5.1597 - low := by
  unfold inv_ordinate_sum_le at h
  rw [← hsplit] at h
  linarith

end PlattZeroSum.v1.Examples
