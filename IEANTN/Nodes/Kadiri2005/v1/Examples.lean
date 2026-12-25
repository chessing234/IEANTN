/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.Kadiri2005.v1.Conclusions

/-!
# Examples: `Kadiri2005.v1`

Use the contrapositive at every allowed height, including t = 2. A zero on
the boundary itself would contradict the non-strict hypothesis in the region.
-/

namespace Kadiri2005.v1.Examples

example (h : zero_free_region) (σ t : ℝ) (ht : 2 ≤ t)
    (hz : riemannZeta (σ + t * Complex.I) = 0) :
    σ < 1 - 1 / (5.69693 * Real.log t) :=
  lt_of_not_ge fun hσ => h σ t ht hσ hz

end Kadiri2005.v1.Examples
