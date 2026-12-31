module

public import PoreCriterion.Proof
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Star

@[expose] public section

namespace TreeRelease
noncomputable section
open PoreCriterion

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Sum of ordinary graph distances from a vertex. -/
def transmission (i : V) : ℝ := ∑ j, (G.dist i j : ℝ)

/-- Sum of ordinary graph distances over unordered pairs. -/
def wiener : ℝ := (∑ i, transmission G i) / 2

/-- A star has a vertex adjacent to every other vertex. -/
def IsStar : Prop := ∃ r, ∀ i, i ≠ r → G.Adj i r

variable [DecidableRel G.Adj]

def rates : Weights V := fun i j => if G.Adj i j then 1 else 0

def LeafEdge (i j : V) : Prop := G.degree i = 1 ∧ G.Adj i j

/-- Paths and subdivided stars whose arms have equal lengths. -/
def EqualArms : Prop :=
  (∀ i, G.degree i ≤ 2) ∨
  ∃ r, (∀ i, i ≠ r → G.degree i ≤ 2) ∧
    ∀ i j, G.degree i = 1 → G.degree j = 1 → G.dist i r = G.dist j r

/-- Transfer t from i to j, starting at the constant load. -/
def moved [DecidableEq V] (i j : V) (K t : ℝ) : Vec V :=
  fun u => K / Fintype.card V + (if u = j then t else 0) - (if u = i then t else 0)

end
end TreeRelease
