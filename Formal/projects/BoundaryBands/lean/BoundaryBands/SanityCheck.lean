module

import BoundaryBands.Defs
import Mathlib.Tactic

namespace BoundaryBands.Sanity

noncomputable def three : Grid 3 :=
  ⟨0, ![0,2,3], ![0,7/2,0], ![0,1,0], fun i j => if i=1 ∧ j=2 then 9/2 else 0⟩

example : threshold three 1 = 7/2 := by norm_num [three, threshold]

example : jump three ![0,4,0] 1 = -1/2 := by
  norm_num [jump,tail,three,Fin.sum_univ_succ]

end BoundaryBands.Sanity
