module

public import PoreCriterion.Proof

@[expose] public section

namespace BoundaryBands
noncomputable section
open PoreCriterion

abbrev Row (n : ℕ) := Vec (Fin n)

structure Grid (n : ℕ) where
  lo : Fin n
  T : Row n
  bias : Row n
  diag : Row n
  upper : Weights (Fin n)

variable {n : ℕ}

def Internal (g : Grid n) (i : Fin n) : Prop := g.lo < i ∧ i.val+1 < n

def tail (g : Grid n) (x : Row n) (i : Fin n) : ℝ :=
  ∑ j, if i < j then g.upper i j * x j else 0

def jump (g : Grid n) (x : Row n) (i : Fin n) :=
  g.bias i - g.diag i * x i + tail g x i

def threshold (g : Grid n) (i : Fin n) := g.bias i / g.diag i

def sec (g : Grid n) (p : Row n) (i j : Fin n) := (p j - p i)/(g.T j - g.T i)

def changeAt (x v : Row n) (t : ℝ) : Row n := fun i => x i + t*v i

/-- Finite polynomial first variation and a triangular sign condition on price slopes.
No assumption of convexity, optimality or existence of a multiplier. -/
structure Law (g : Grid n) (F : Row n → ℝ) (p : Row n → Row n) : Prop where
  inc : StrictMono g.T
  pos : ∀ i, Internal g i → 0 < g.bias i ∧ 0 < g.diag i
  nn : ∀ i, Internal g i → ∀ j, i < j → 0 ≤ g.upper i j
  cont : Continuous F
  variation : ∀ x v, ∃ q : ℝ, ∀ t : ℝ,
    F (changeAt x v t) = F x + t * pair (p x) v + t^2*q
  slopes : ∀ x (i j k : Fin n), g.lo ≤ i → i.val+1 = j.val → j.val+1 = k.val →
    sec g (p x) j k - sec g (p x) i j = jump g x j

def Allowed (g : Grid n) (K : ℝ) (x : Row n) : Prop :=
  Mass x K ∧ ∀ i, i < g.lo → x i = 0

def Feasible (g : Grid n) (K B : ℝ) (x : Row n) : Prop :=
  Allowed g K x ∧ pair g.T x = B

def Best (g : Grid n) (F : Row n → ℝ) (K B : ℝ) (x : Row n) : Prop :=
  Feasible g K B x ∧ ∀ y, Feasible g K B y → F x ≤ F y

def Straddles (x : Row n) (i : Fin n) : Prop :=
  ∃ j k, j < i ∧ i < k ∧ 0 < x j ∧ 0 < x k

def Band (g : Grid n) (x : Row n) : Prop :=
  ∀ i, Internal g i → 0 ≤ jump g x i ∧ (Straddles x i → jump g x i = 0)

def Block (x : Row n) (a b : Fin n) : Prop :=
  a ≤ b ∧ ∀ i, 0 < x i ↔ a ≤ i ∧ i ≤ b

def Ordered (x y : Row n) : Prop :=
  ∀ i j, i < j → x i < y i → x j ≤ y j

/-- Descending substitution on a proposed block. One pass computes the
constant coefficient and a second computes the coefficient of x(b). -/
def backward (g : Grid n) (b : Fin n) (u t : ℝ) : ℕ → Row n
  | 0 => fun _ => 0
  | k+1 => fun i =>
      if i = b then t else if i < b then
        (u*g.bias i + tail g (backward g b u t k) i) / g.diag i
      else 0

def excess (g : Grid n) (a : Fin n) (v : Row n) :=
  ∑ i, if a < i then (g.T i-g.T a)*v i else 0

def denominator (g : Grid n) (a b : Fin n) :=
  excess g a (backward g b 0 1 n)

def terminal (g : Grid n) (K B : ℝ) (a b : Fin n) :=
  (B - g.T a*K - excess g a (backward g b 1 0 n)) / denominator g a b

def formula (g : Grid n) (K B : ℝ) (a b : Fin n) : Row n :=
  let t := terminal g K B a b
  let v : Row n := fun i =>
    if a < i then backward g b 1 0 n i + t * backward g b 0 1 n i else 0
  fun i => if i = a then K - ∑ j, v j else v i

end
end BoundaryBands
