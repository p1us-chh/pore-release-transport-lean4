module

import PoreCriterion.Defs
import Mathlib.Tactic

namespace PoreCriterion.Sanity

example : Mass (uniform (Fin 3) 3) 3 := by
  norm_num [Mass,uniform,Fin.sum_univ_succ]

example : four 0 2 = 1/6 ∧ five 3 4 = 1/18 := by
  norm_num [four,five,blocks]

example : ¬ supportTest (fun _ : Fin 2 => 1) (fun i => i.val) := by
  intro h
  have hh := h 1 0 (by norm_num)
  norm_num at hh

end PoreCriterion.Sanity
