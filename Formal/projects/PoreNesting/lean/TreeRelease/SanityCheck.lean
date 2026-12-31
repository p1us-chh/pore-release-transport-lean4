module

import TreeRelease.Target
import Mathlib.Tactic

namespace TreeRelease.Sanity
open PoreCriterion SimpleGraph
noncomputable section

def G := starGraph (0 : Fin 3)
instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel (starGraph (0 : Fin 3)).Adj)
def T : Weights (Fin 3) := ![![0,1,1], ![2,0,3], ![2,3,0]]

example : G.IsTree := isTree_starGraph _
example : LeafEdge G 1 0 := by
  exact ⟨degree_starGraph_of_ne_center (by decide : (1 : Fin 3) ≠ 0), by simp [G]⟩

example : Response (rates G) (fun _ => 1) T := by
  intro j
  constructor
  · intro i hi
    rw [Finset.mem_singleton.mp hi]
    fin_cases j <;> norm_num [T]
  · intro i hi
    fin_cases i <;> fin_cases j <;>
      simp at hi <;> norm_num [T,lap,rates,G, Fin.sum_univ_succ]

example : score T 1 - score T 0 = 1 ∧ scale T = 4 := by
  norm_num [score,scale,T,readAt,Fin.sum_univ_succ]

example : moved (1 : Fin 3) 0 3 (1/2) = ![3/2,1/2,1] := by
  ext i
  fin_cases i <;> norm_num [moved]

end
end TreeRelease.Sanity
