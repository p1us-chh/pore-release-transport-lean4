module

import PoreNesting.Target
import Mathlib.Tactic

namespace PoreNesting.Sanity
open PoreCriterion
noncomputable section

def T : Weights (Fin 3) := ![![0,1,1], ![2,0,3], ![2,3,0]]

example : Mass (spot (1 : Fin 3) (3/4)) (3/4) := by
  constructor
  · intro i
    unfold spot
    split <;> norm_num
  simp [spot]

example : normalize 3 (spot (0 : Fin 3) 3) = spot 0 (3/2) := by
  ext i
  fin_cases i <;> norm_num [normalize,spot]

example : Screen T := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    norm_num [green,scale,readAt,T,Fin.sum_univ_succ] at *

example : stage (Fin 3) 6 = 2 := by norm_num [stage]

end
end PoreNesting.Sanity
