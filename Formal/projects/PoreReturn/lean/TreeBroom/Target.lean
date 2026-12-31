module

public import TreeBroom.Defs

@[expose] public section

namespace TreeBroom
open TreeRelease PoreCriterion

/-- Every integer in the transmission interval occurs on the lower
frontier. Every displayed split has an actual marked tree. -/
def Realization (n : ℕ) : Prop :=
  (∀ h : ℕ, n-1 ≤ h → 2*h ≤ n*(n-1) → ∃ k x, Valid n k x ∧ depthSum n k x = h) ∧
  (∀ k x, Valid n k x →
    ∃ (G : SimpleGraph (Fin n)) (r : Fin n),
      G.IsTree ∧ Fan G r n k x ∧ transmission G r = depthSum n k x ∧
      wiener G = indexValue n k x ∧
      (2 ≤ k → ∃! b, G.Adj r b))

/-- Sharp bounds for all marked trees, with equality and stability. -/
def TreeBroomTarget : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    Realization n ∧
    (∀ c : ℝ, 0 ≤ c → ∃ t, Handle n c t) ∧
    Handle n 4 ((n+3)/4) ∧
    6 * leastGap n = sixGap n ((n+3)/4 : ℕ) ∧
    (n < 12 → 0 < leastGap n) ∧
    (12 ≤ n → leastGap n < 0) ∧
    ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V],
      Fintype.card V = n →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.IsTree →
      ∀ r : V,
        (∃ a : Fin n → ℕ, Profile G r a ∧
          transmission G r = (∑ i, a i : ℕ) ∧
          (n:ℝ)-1 ≤ transmission G r ∧
          2*transmission G r ≤ (n : ℝ)*(n-1) ∧
          ∀ k x, Valid n k x → transmission G r = depthSum n k x →
            (∑ i, ((a i : ℝ) - packed n k x i)^2) ≤
              wiener G - indexValue n k x) ∧
        (∀ k x, Valid n k x →
          (Fan G r n k x ↔
            transmission G r = depthSum n k x ∧ wiener G = indexValue n k x)) ∧
        (∀ c : ℝ, 0 ≤ c →
          front n c ≤ c * wiener G - n * transmission G r ∧
          (c * wiener G - n * transmission G r = front n c ↔
            ∃ t, Handle n c t ∧ Fan G r n (t+1) 0)) ∧
        (∀ T, Response (rates G) (fun _ => 1) T →
          ∀ b, LeafEdge G r b →
            leastGap n ≤ score T r - score T b ∧
            (score T r - score T b = leastGap n ↔
              ∃ t, Handle n 4 t ∧ Fan G r n (t+1) 0))

end TreeBroom
