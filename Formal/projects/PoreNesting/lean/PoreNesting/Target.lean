module

public import PoreNesting.Defs

@[expose] public section

namespace PoreNesting
open TreeRelease PoreCriterion

def General : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
    (c : Weights V), Network c →
    ∀ T, Response c (fun _ => 1) T →
      (∀ h s, 0 < s → ∃! x, Best T h s x) ∧
      (∀ h s x, Best T h s x ↔ Mass x s ∧ supportTest x (field T h x)) ∧
      (∀ β K, 0 < β → 0 < K → ∀ x, Mass x K →
        (Minimizes c β K x ↔ Best T (score T) (stage V K) (normalize K x))) ∧
      (Nested T ↔ Maximum T) ∧
      (Increasing T ↔ Nested T) ∧
      (Screen T → Increasing T) ∧
      (Fintype.card V ≤ 4 → Screen T) ∧
      (Increasing T → Progressive c) ∧
      (∀ i j, i ≠ j →
        (Switch T i j ↔ operator T (spot j 1) j < operator T (spot j 1) i))

def TreeTest : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.IsTree → 3 ≤ Fintype.card V →
    (Fintype.card V ≤ 7 → LeafTest G) ∧
    (∀ T, Response (rates G) (fun _ => 1) T →
      (Screen T ↔ LeafTest G) ∧
      (Nested T ↔ LeafTest G) ∧
      (LeafTest G → Progressive (rates G)) ∧
      (∀ i j, LeafEdge G i j →
        (Switch T i j ↔
          2*wiener G < (Fintype.card V : ℝ) *
            (transmission G i - (Fintype.card V - 1 : ℝ)))))

/-- The first order with a bad linear term is eight on unit trees.
This is a statement over all fixed terms h, including deliberately
chosen ones. It does not assert failure for the specific score T. -/
def Sharp : Prop :=
  ∀ n : ℕ, 8 ≤ n →
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (i j : Fin n),
      G.IsTree ∧ LeafEdge G i j ∧ ¬ LeafTest G ∧
      (∃! T, Response (rates G) (fun _ => 1) T) ∧
      ∀ T, Response (rates G) (fun _ => 1) T →
        ¬ Nested T ∧ Switch T i j

def PoreNestingTarget : Prop := General ∧ TreeTest ∧ Sharp

end PoreNesting
