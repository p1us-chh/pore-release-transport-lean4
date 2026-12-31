module

public import PoreLimit.Defs

@[expose] public section

namespace PoreLimit
open PoreCriterion PorePath Filter Topology

def PoreLimitTarget : Prop :=
  (∀ n : ℕ, 3 ≤ n →
    (∀ a : ℕ, 2*a < n →
      (n-2*a ≤ 2 → threshold n a = 0) ∧
      (3 ≤ n-2*a → floorMass (n-2*a) < threshold n a)) ∧
    (∀ a : ℕ, 2*(a+1) < n → threshold n (a+1) < threshold n a) ∧
    ∀ K β : ℝ, 0 < K → 0 < β →
    ∀ x, Minimizes (path n) β K x →
    ∀ i : Fin n, (0 < x i ↔ threshold n (depth n i.val) < K) ∧
      (0 < x i → ((n - 2*depth n i.val : ℕ) : ℝ) < 4*K+2)) ∧
  (∀ s : ℕ, 3 ≤ s →
    Expansion s (fun a => threshold (lengthAt s a) a)
      (floorMass s) (3 * (floorMass s)^2)) ∧
  (∀ s : ℕ, 0 < s → ∀ K : ℝ, 0 < K → floorMass s < K → 4*K ≤ s →
    (∀ᶠ a in atTop, let n := lengthAt s a
      First n K a ∧
      ∀ β : ℝ, 0 < β →
        (∀ x, Minimizes (path n) β K x ↔ x = view n (design n K a)) ∧
        ∀ i < n, (0 < design n K a i ↔ a ≤ i ∧ i < a+s)) ∧
    ∀ j < s, Expansion s (fun a => design (lengthAt s a) K a (a+j))
      (plateau s K j) (correction s K j))

end PoreLimit
