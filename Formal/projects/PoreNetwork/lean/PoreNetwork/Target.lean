module

public import PoreNetwork.Defs

@[expose] public section

namespace PoreNetwork

/-- Exact variation on every finite connected symmetric conductance network.
All moments are obtained from Dirichlet equations. No inverse is assumed. -/
def PoreNetworkTarget : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (c : Weights V), Network c →
    (∃! T, Response c (fun _ => 1) T) ∧
    ∀ (T : Weights V), Response c (fun _ => 1) T →
    ∀ β K : ℚ, 0 < β → 0 < K →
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
      ∀ t : ℚ, 0 < t → t < 1 → Mass (blend t x y) K ∧
        ∀ Z A, Moments c β (blend t x y) Z A →
          variance Z A = (1-t)*variance X U + t*variance Y W -
            t*(1-t)*curvature c T (offset X Y) ∧
          (x ≠ y → variance Z A < (1-t)*variance X U + t*variance Y W)

end PoreNetwork
