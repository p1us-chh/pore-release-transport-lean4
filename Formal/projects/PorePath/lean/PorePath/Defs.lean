module

public import PoreCriterion.Proof

@[expose] public section

namespace PorePath
noncomputable section
open PoreCriterion

abbrev Seq := ℕ → ℝ

def path (n : ℕ) : Weights (Fin n) := fun i j =>
  if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

def view (n : ℕ) (f : Seq) : Vec (Fin n) := fun i => f i.val

def spike (a : ℕ) : Seq := fun i => if i=a then 1 else 0

def ends (s : ℕ) : Seq := fun i => spike 0 i + spike (s-1) i

def alpha (n : ℕ) : ℝ := ((n:ℝ)^2 - 1)/6

def shrink (A S : ℝ) := A / (A+1+A*S)

/-- A screened path response with one unit input at each end.
The two inputs coincide at length one. -/
def profile (A : ℝ) : ℕ → Seq
  | 0 => fun _ => 0
  | 1 => fun _ => 2
  | 2 => fun _ => 1
  | s+3 => fun i =>
      let h := profile A (s+1)
      let r := shrink A (h 0)
      if i=0 ∨ i=s+2 then 1-r else r*h (i-1)

def base (n : ℕ) (K : ℝ) := 1+2*K/n

def force (n : ℕ) (K : ℝ) := ((n:ℝ)+K)/2

def gap (n : ℕ) (K : ℝ) (a : ℕ) := force n K - a*base n K

def cost (n : ℕ) (K : ℝ) (a : ℕ) :=
  a*gap n K a/2 + (a:ℝ)*(a-1:ℝ)*base n K/6

def ratio (a : ℕ) : ℝ := (a:ℝ)/(a+1:ℝ)

def tip (n a : ℕ) := profile (alpha n) (n-2*a) 0

/-- Endpoint value used to test the interval starting at a.
For a singleton its true load is rim minus loss. -/
def rim (n : ℕ) (K : ℝ) (a : ℕ) :=
  (base n K - gap n K a * tip n a - (1-tip n a)*cost n K a/alpha n) /
    (1-ratio a*(1-tip n a))

def loss (n : ℕ) (K : ℝ) (a : ℕ) := cost n K a/alpha n - ratio a * rim n K a

def First (n : ℕ) (K : ℝ) (a : ℕ) : Prop :=
  2*a < n ∧ 0 ≤ rim n K a ∧ ∀ j < a, rim n K j < 0

def core (n : ℕ) (K : ℝ) (a : ℕ) : Seq := fun j =>
  base n K - (gap n K a - loss n K a)*profile (alpha n) (n-2*a) j

def design (n : ℕ) (K : ℝ) (a : ℕ) : Seq := fun i =>
  if a ≤ i ∧ i < n-a then core n K a (i-a) - loss n K a * ends (n-2*a) (i-a)
  else 0

def critical (n : ℕ) : ℝ := n * (n*tip n 0 - 2) / (4 - n*tip n 0)

end
end PorePath
