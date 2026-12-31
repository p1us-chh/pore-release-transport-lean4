module

public import TreeBroom.Proof

@[expose] public section

namespace PoreReturn
open PoreCriterion TreeRelease
noncomputable section

/-- The six-site path has five successive edge rates 2,1,8,3,5. -/
def edgeWeight : Fin 6 → ℤ := ![2,1,8,3,5,0]

def sixEdge (i j : Fin 6) : ℤ :=
  if i.val+1 = j.val then edgeWeight i
  else if j.val+1 = i.val then edgeWeight j else 0

def six : Weights (Fin 6) := fun i j => sixEdge i j

/-- Site 0 is the handle end. Site 4 is the hub and sites 5 through 11
are its extra leaves. -/
def broom : SimpleGraph (Fin 12) := TreeBroom.model 12 5 0

instance : DecidableRel broom.Adj :=
  fun i j => inferInstanceAs (Decidable
    (i ≠ j ∧ (TreeBroom.back 5 0 i = j ∨ TreeBroom.back 5 0 j = i)))

/-- Integer pairs are read as rational cuts. Site 0 starts occupied.
All other sites first enter above their individual entry cuts. -/
structure Rule (n : ℕ) where
  peak : ℤ × ℤ
  leave : ℤ × ℤ
  enter : Fin n → ℤ × ℤ

def cut (q : ℤ × ℤ) : ℝ := q.1 / (q.2:ℝ)

def sixRule : Rule 6 where
  peak := (34,4299)
  leave := (34,29)
  enter := ![(402242,284077),(34,4299),(1097,782),(84910495828,17548732193),
    (1053915464,256046249),(567228477611,74354781186)]

def unitRule : Rule 12 where
  peak := (1,92)
  leave := (1,3)
  enter := fun i =>
    if i.val = 0 then (133,314) else
    if i.val = 1 then (1,92) else
    if i.val = 2 then (64,175) else
    if i.val = 3 then (928677,809225) else
    if i.val = 4 then (1880067808,683246315) else
    (121120782946,7594967961)

def shiftedRule : Rule 12 where
  peak := (8,747)
  leave := (8,23)
  enter := fun i =>
    if i.val = 0 then (8,21) else
    if i.val = 1 then (8,747) else
    if i.val = 2 then (128,355) else
    if i.val = 3 then (640072,566145) else
    if i.val = 4 then (61738796,22831059) else
    (32316614056,2104189489)

variable {n : ℕ}

def Active (R : Rule n) (K : ℝ) (i : Fin n) : Prop :=
  (i.val = 0 ∧ K < cut R.leave) ∨ cut (R.enter i) < K

def Follows (R : Rule n) (K : ℝ) (x : Vec (Fin n)) : Prop :=
  (∀ i, 0 < x i ↔ Active R K i) ∧
  (∀ i : Fin n, i.val = 0 →
    (K ≤ cut R.peak → x i = K) ∧
    (cut R.peak < K → K ≤ cut R.leave →
      x i = (cut R.leave-K)*cut R.peak/(cut R.leave-cut R.peak)))

/-- This offset changes the coefficient C to C + d. The unmodified
random-target model has d=0. -/
def adjusted (T : Weights (Fin n)) (d K : ℝ) (x : Vec (Fin n)) : Vec (Fin n) :=
  fun i => price T K x i + 2*d*act T x i

def Tracks (c : Weights (Fin n)) (R : Rule n) : Prop :=
  Network c ∧ ∀ β K : ℝ, 0 < β → 0 < K →
    (∃! x, Minimizes c β K x) ∧
    ∀ x, Minimizes c β K x → Follows R K x

end
end PoreReturn
