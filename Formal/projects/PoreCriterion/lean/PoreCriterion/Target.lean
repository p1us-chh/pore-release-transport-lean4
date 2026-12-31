module

public import PoreCriterion.Defs

@[expose] public section

namespace PoreCriterion


/-- Exact variation on every finite connected symmetric conductance network.
All moments are obtained from Dirichlet equations. No inverse is assumed. -/
def RealMoments : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (c : Weights V), Network c →
    (∃! T, Response c (fun _ => 1) T) ∧
    ∀ (T : Weights V), Response c (fun _ => 1) T →
    ∀ β K : ℝ, 0 < β → 0 < K →
    (∀ x : Vec V, Mass x K →
      (∃! P : Weights V × Weights V, Moments c β x P.1 P.2) ∧
      ∀ X U, Moments c β x X U →
        mean X = (1+K/Fintype.card V) * scale T / Fintype.card V ∧
        (∀ i, lap c (departure T X K) i = x i - K/Fintype.card V) ∧
        stored β K x X = mean X + β + energy c (departure T X K) / K ∧
        mean X + β ≤ stored β K x X ∧
        (stored β K x X = mean X + β ↔ ∀ i, x i = K/Fintype.card V)) ∧
    ∀ x y : Vec V, Mass x K → Mass y K → ∀ X U Y W,
      Moments c β x X U → Moments c β y Y W →
      (∀ i, lap c (offset X Y) i = y i - x i) ∧
      (∑ i, offset X Y i) = 0 ∧
      (x ≠ y → 0 < curvature c T (offset X Y)) ∧
      ∀ t : ℝ, 0 < t → t < 1 → Mass (blend t x y) K ∧
        ∀ Z A, Moments c β (blend t x y) Z A →
          variance Z A = (1-t)*variance X U + t*variance Y W -
            t*(1-t)*curvature c T (offset X Y) ∧
          (x ≠ y → variance Z A < (1-t)*variance X U + t*variance Y W)

/-- The two directions of the simpler outlet-mean test both fail. -/
def Separation : Prop :=
  (Network four ∧ ∃ T, Response four (fun _ => 1) T ∧
    ¬ Flat (readAt T) ∧ Flat (score T)) ∧
  (Network five ∧ ∃ T, Response five (fun _ => 1) T ∧
    Flat (readAt T) ∧ ¬ Flat (score T))

def PoreCriterionTarget : Prop :=
  RealMoments ∧ Separation ∧
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (c : Weights V), Network c →
    ∀ T, Response c (fun _ => 1) T →
    let n := (Fintype.card V : ℝ)
    let G := green T
    (∀ i j, G i j = G j i) ∧ (∀ i, ∑ j, G i j = 0) ∧
    (∀ i j, lap c (G j) i = (if i=j then 1 else 0) - 1/n) ∧
    (∀ i, score T i = 2 * pair (readAt T) (readAt T) + n^2 * centrality G i) ∧
    ∀ β K : ℝ, 0 < β → 0 < K →
      (∃! x, Minimizes c β K x) ∧
      (Minimizes c β K (uniform V K) ↔ Flat (score T)) ∧
      (Minimizes c β K (uniform V K) ↔ Flat (centrality G)) ∧
      ∀ x, Mass x K →
        (Minimizes c β K x ↔ supportTest x (price T K x)) ∧
        (∀ i, lap c (lap c (price T K x)) i =
          (1+K/n) * lap c (lap c (score T)) i + 2 * scale T * lap c x i +
          2 * n * (x i - K/n)) ∧
        ∀ y, Mass y K → ∀ X U Y W, Moments c β x X U → Moments c β y Y W →
          variance Y W - variance X U =
            (2/n^2) * pair (price T K x) (fun i => y i - x i) + curvature c T (offset X Y)

end PoreCriterion
