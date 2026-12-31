module

public import PoreReturn.Defs

@[expose] public section

namespace PoreReturn
open PoreCriterion TreeRelease

/-- At an explicit interior budget the weighted path has a gap in its support. -/
def Hole : Prop :=
  ∀ β : ℝ, 0 < β → ∀ x, Minimizes six β (9/2) x →
    0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 3 = 0 ∧ 0 < x 4 ∧ x 5 = 0

/-- The shifted certificate is also useful for larger networks with
equally many copies of each vertex. -/
def Shifted : Prop :=
  ∀ T, Response (rates broom) (fun _ => 1) T → ∀ K : ℝ, 0 < K →
    ∃ x, Mass x K ∧ supportTest x (adjusted T 3 K x) ∧ Follows shiftedRule K x

def PoreReturnTarget : Prop :=
  broom.IsTree ∧ LeafEdge broom 0 1 ∧
  Tracks (rates broom) unitRule ∧ Tracks six sixRule ∧ Hole ∧ Shifted

end PoreReturn
