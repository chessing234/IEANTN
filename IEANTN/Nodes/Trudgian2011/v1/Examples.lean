/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.Trudgian2011.v1.Conclusions
import Mathlib.Tactic.Linarith

/-!
# Examples: `Trudgian2011.v1`

The two lower endpoints can vary independently above 168π. The absolute
difference of the integrals has a bound depending only on the shared upper endpoint.
-/

namespace Trudgian2011.v1.Examples

open IEANTN

example (h : integral_S_bound) (a b T : ℝ)
    (ha : 168 * Real.pi < a) (hb : 168 * Real.pi < b) (hat : a < T) (hbt : b < T) :
    |(∫ t in Set.Ioc a T, zetaS t) - (∫ t in Set.Ioc b T, zetaS t)| ≤
      4.134 + 0.118 * Real.log T := by
  obtain ⟨la, ua⟩ := abs_le.mp (h a T ha hat)
  obtain ⟨lb, ub⟩ := abs_le.mp (h b T hb hbt)
  apply abs_le.mpr
  constructor <;> linarith

end Trudgian2011.v1.Examples
