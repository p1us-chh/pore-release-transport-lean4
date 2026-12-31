module

import PoreNetwork.Target
import Mathlib.Tactic

namespace PoreNetwork.Sanity
set_option maxHeartbeats 2600000

/-- Unit three-vertex path with the second vertex in the middle. -/
def edges : Weights (Fin 3) :=
  fun i j => if (i = 1 ∧ j ≠ 1) ∨ (i ≠ 1 ∧ j = 1) then 1 else 0

example : Network edges := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold edges
    split <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [edges]
  · intro s hs hne
    by_cases h : 1 ∈ s
    · obtain ⟨j,hj⟩ : ∃ j, j ∉ s := by
        by_contra! hall
        exact hne (Finset.eq_univ_of_forall hall)
      have hj' : j ≠ 1 := fun he => hj (he.symm ▸ h)
      exact ⟨1,h,j,hj,by simp [edges,hj']⟩
    · obtain ⟨i,hi⟩ := hs
      have hi' : i ≠ 1 := fun he => h (he ▸ hi)
      exact ⟨i,hi,1,h,by simp [edges,hi']⟩

def x : Vec (Fin 3) := ![1,1,1]
def y : Vec (Fin 3) := ![4/5,7/5,4/5]
def X : Weights (Fin 3) := ![![0,4,6],![2,0,2],![6,4,0]]
def U : Weights (Fin 3) := ![![0,44,70],![10,0,10],![70,44,0]]
def Y : Weights (Fin 3) := ![![0,21/5,6],![9/5,0,9/5],![6,21/5,0]]
def W : Weights (Fin 3) :=
  ![![0,1154/25,1734/25],![202/25,0,202/25],![1734/25,1154/25,0]]

example : Mass x 3 ∧ Mass y 3 := by
  norm_num [Mass,x,y,Fin.forall_fin_succ,Fin.sum_univ_succ]

example : Moments edges 1 x X U := by
  norm_num [Moments,Response,Grounded,forcing,lap,edges,x,X,U,
    Fin.forall_fin_succ,Fin.sum_univ_succ]

example : Moments edges 1 y Y W := by
  norm_num [Moments,Response,Grounded,forcing,lap,edges,y,Y,W,
    Fin.forall_fin_succ,Fin.sum_univ_succ]

/-- Uniform loading on the path minimizes the stored mean but loses in variance. -/
example : mean X = 8/3 ∧ mean Y = 8/3 ∧
    variance X U = 184/9 ∧ variance Y W = 916/45 ∧
    variance Y W < variance X U ∧
    stored 1 3 x X = 11/3 ∧ stored 1 3 y Y = 277/75 ∧
    stored 1 3 x X < stored 1 3 y Y := by
  norm_num [variance,mean,readAt,stored,pair,x,y,X,Y,U,W,Fin.sum_univ_succ]

end PoreNetwork.Sanity
