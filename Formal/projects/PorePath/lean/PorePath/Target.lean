module

public import PorePath.Defs

@[expose] public section

namespace PorePath
open PoreCriterion

/-- The actual path and the moment problem, with no assumptions about the
active set, the price, or the screened Green function. -/
def PorePathTarget : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    Network (path n) ∧
    (∃! T, Response (path n) (fun _ => 1) T) ∧
    (∀ T, Response (path n) (fun _ => 1) T →
      scale T = n * alpha n ∧
      ∀ i : Fin n, lap (path n) (lap (path n) (score T)) i =
        (n:ℝ)^2 * ends n i.val - 2*n) ∧
    2 < n*tip n 0 ∧ n*tip n 0 < 4 ∧ 0 < critical n ∧
    ∀ K β : ℝ, 0 < K → 0 < β →
      (∃! a, First n K a) ∧
      ∀ a, First n K a →
        let x := design n K a
        Mass (view n x) K ∧
        (∀ y, Minimizes (path n) β K y ↔ y = view n x) ∧
        (∀ i < n, x i = x (n-1-i)) ∧
        (∀ i < n, i < a ∨ n-1-i < a → x i = 0) ∧
        (∀ i < n, a < i → a < n-1-i → 0 < x i) ∧
        x a = (if n-2*a = 1 then K else rim n K a) ∧
        (0 < x 0 ↔ critical n < K)

end PorePath
