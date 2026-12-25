/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.JohnstonYang.v1.Conclusions

/-!
# Examples: `JohnstonYang.v1`

Use the same row of Table 1 for the numerical and classical bounds. Taking
the minimum checks the ε column and the exponential cutoff together.
-/

namespace JohnstonYang.v1.Examples

open IEANTN

example (hc : theorem_1_1_table_classical) (hn : theorem_1_1_table_numerical)
    (x : ℝ) (hx : Real.exp 3000 ≤ x) :
    Eψ x ≤ min (admissibleBound 8.86 1.514 0.8288 1 x) 3.14e-14 := by
  have row : (3000, 8.86, 1.514, 0.8288, 3.14e-14) ∈ table1 :=
    List.mem_cons_of_mem _ List.mem_cons_self
  exact le_min (hc _ _ _ _ _ row x hx) (hn _ _ _ _ _ row x hx)

end JohnstonYang.v1.Examples
