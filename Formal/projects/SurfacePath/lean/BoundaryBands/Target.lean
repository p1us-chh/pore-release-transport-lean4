module

public import BoundaryBands.Defs

@[expose] public section
namespace BoundaryBands
open PoreCriterion

/-- An ordered optimization theorem. The mean need not be a multiple of K. -/
def BoundaryBandsTarget : Prop :=
  ∀ (n : ℕ) (g : Grid n) (F : Row n → ℝ) (p : Row n → Row n),
  Law g F p → ∀ K : ℝ, 0 < K →
    (∀ B, (∃ x, Feasible g K B x) → ∃! x, Best g F K B x) ∧
    (∀ B x, Best g F K B x ↔ Feasible g K B x ∧ Band g x) ∧
    (∀ B x, Best g F K B x →
      ∃ a b, g.lo ≤ a ∧ Block x a b ∧
        (a < b → 0 < denominator g a b ∧ terminal g K B a b = x b) ∧
        x = formula g K B a b) ∧
    (∀ B C x y, Best g F K B x → Best g F K C y → B < C →
      Ordered x y ∧
      ∀ a b u v, Block x a b → Block y u v → a ≤ u ∧ b ≤ v) ∧
    (∀ i, Internal g i →
      ((∃ B x, Best g F K B x ∧ Straddles x i) ↔ threshold g i < K) ∧
      (threshold g i < K → ∃ x, Best g F K (g.T i*K) x ∧ Straddles x i))

end BoundaryBands
