module

import TreeBroom.Target
import Mathlib.Tactic

namespace TreeBroom.Sanity

example : Valid 8 3 2 := by norm_num [Valid]
example : packed 8 3 2 = ![7,6,5,2,0,0,0,0] := by
  ext i
  fin_cases i <;> rfl
example : depthSum 8 3 2 = 20 := by decide
example : indexValue 8 3 2 = 62 := by
  norm_num [indexValue,depthSum,packed,Fin.sum_univ_succ]
example : Handle 12 4 3 ∧ Handle 12 4 4 ∧ ¬Handle 12 4 2 := by norm_num [Handle]
example : sixGap 11 3 = 24 ∧ sixGap 12 3 = -24 ∧ sixGap 12 4 = -24 := by
  norm_num [sixGap]

end TreeBroom.Sanity
