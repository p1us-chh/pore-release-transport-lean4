module

public import TreeRelease.Defs

@[expose] public section

namespace TreeRelease
open PoreCriterion

/-- Exact loss or gain along a pendant edge, including the quadratic term.
The rest of the connected graph may contain cycles. -/
def PendantTransfer : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    ∀ T, Response (rates G) (fun _ => 1) T →
    let n := (Fintype.card V : ℝ)
    ∀ i j, LeafEdge G i j →
      score T i - score T j = 3 * scale T - n * readAt T i - n*(n-1) ∧
      ∀ β K t : ℝ, 0 < β → 0 < K → 0 ≤ t → t ≤ K/n →
        Mass (moved i j K t) K ∧
        ∀ X U Y Z, Moments (rates G) β (uniform V K) X U →
          Moments (rates G) β (moved i j K t) Y Z →
          variance Y Z - variance X U =
            (2/n^2) * ((scale T + n - 1)*t^2 -
              (1 + K/n) * (score T i - score T j)*t)

/-- A sharp leaf-transmission inequality with equality classification and
its consequences for the empty-network score and uniform placement. -/
def TreeReleaseTarget : Prop :=
  PendantTransfer ∧
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.IsTree → 3 ≤ Fintype.card V →
    let n := (Fintype.card V : ℝ)
    let W := wiener G
    Network (rates G) ∧
    (∃! T, Response (rates G) (fun _ => 1) T) ∧
    (n-1)^2 ≤ W ∧ (W = (n-1)^2 ↔ IsStar G) ∧
    ∀ T, Response (rates G) (fun _ => 1) T →
      scale T = W ∧
      (∀ i j, T i j + T j i = n * G.dist i j) ∧
      (∀ i, n * readAt T i = n * transmission G i - W) ∧
      (∀ i j, LeafEdge G i j →
        score T i - score T j = 4*W - n * transmission G i - n*(n-1)) ∧
      (∃ i j, LeafEdge G i j ∧
        (∀ u, G.degree u = 1 → transmission G i ≤ transmission G u) ∧
        (∀ u v, LeafEdge G u v → score T u - score T v ≤ score T i - score T j) ∧
        (n-1) * transmission G i ≤ 3*W - n*(n-1) ∧
        ((n-1) * transmission G i = 3*W - n*(n-1) ↔ EqualArms G) ∧
        n + (n-4)*W/(n-1) ≤ score T i - score T j ∧
        (score T i - score T j = n + (n-4)*W/(n-1) ↔ EqualArms G) ∧
        (n-2)^2 ≤ score T i - score T j) ∧
      (5 ≤ Fintype.card V →
        ((∀ i j, score T i - score T j ≤ (n-2)^2) ↔ IsStar G)) ∧
      ∀ β K : ℝ, 0 < β → 0 < K → ¬ Minimizes (rates G) β K (uniform V K)

end TreeRelease
