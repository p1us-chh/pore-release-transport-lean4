module

public import TreeRelease.Proof

@[expose] public section

namespace TreeBroom
open TreeRelease PoreCriterion
noncomputable section

/-- The split at position k has x vertices below the second hub.
The stem runs from the mark at 0 through the first hub at k-1 to k. -/
def Valid (n k x : ℕ) : Prop := 1 ≤ k ∧ k < n ∧ x ≤ n-1-k

/-- Sorted numbers of strict descendants. -/
def packed (n k x : ℕ) (i : Fin n) : ℕ :=
  if i.val < k then n-1-i.val else if i.val = k then x else 0

def depthSum (n k x : ℕ) : ℕ := ∑ i, packed n k x i

def indexValue (n k x : ℕ) : ℝ :=
  (n : ℝ)*(n-1) + (n-2)*depthSum n k x - ∑ i, (packed n k x i : ℝ)^2

/-- A handle of t edges starting at the mark.
For endpoint values of the price c, two consecutive lengths can tie. -/
def Handle (n : ℕ) (c : ℝ) (t : ℕ) : Prop :=
  1 ≤ t ∧ t ≤ n-2 ∧ c*(t-1) ≤ n ∧ (t = n-2 ∨ (n : ℝ) ≤ c*t)

/-- Lower support function for c W minus n times the marked transmission. -/
def front (n : ℕ) (c : ℝ) : ℝ :=
  c*n*(n-1) + ∑ i : Fin n,
    min 0 (((n-1-i.val : ℕ) : ℝ) * (c*((i.val : ℝ)-1)-n))

def leastGap (n : ℕ) : ℝ := front n 4 - (n : ℝ)*(n-1)

def sixGap (n t : ℝ) : ℝ :=
  6*(n-2)^2 - (t-1)*(6*(n-2)*n-3*t*(5*n-8)+4*t*(2*t-1))

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The tree consists of the ordered stem 0,...,k and individual leaves
attached at k-1 or k, with exactly x of the latter. -/
def Fan (G : SimpleGraph V) (r : V) (n k x : ℕ) : Prop :=
  ∃ (q : Rooted G r) (e : Fin n ≃ V),
    (∀ i : Fin n, i.val = 0 → e i = r) ∧
    (∀ i j : Fin n, j.val ≤ k → i.val + 1 = j.val → q.up (e j) = e i) ∧
    (∀ i : Fin n, k < i.val →
      (e.symm (q.up (e i))).val = k-1 ∨ (e.symm (q.up (e i))).val = k) ∧
    (∀ i : Fin n, i.val = k → (q.sons (e i)).card = x)

/-- Profile of a marked tree. The edge potential in the empty model
equals the number of descendants including the vertex itself. -/
def Profile (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    {n : ℕ} (a : Fin n → ℕ) : Prop :=
  Antitone a ∧
  ∃ (T : Weights V) (q : Rooted G r) (e : Fin n ≃ V),
    Response (rates G) (fun _ => 1) T ∧
    (∀ i : Fin n, i.val = 0 → e i = r) ∧
    ∀ i : Fin n, q.size T (e i) = (a i : ℝ)+1

end
end TreeBroom
