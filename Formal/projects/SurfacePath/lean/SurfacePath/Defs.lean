module

public import BoundaryBands.Proof
public import PorePath.Proof

@[expose] public section
namespace SurfacePath
noncomputable section
open PoreCriterion BoundaryBands Finset

variable {V : Type} [Fintype V]

def Passage (c : Weights V) (E : Finset V) (β : ℝ) (x X U : Vec V) : Prop :=
  Grounded c E (fun i => 1+x i) X ∧ Grounded c E (forcing β x X) U

def avg (X : Vec V) := (∑ i, X i) / Fintype.card V

def scatter (X U : Vec V) := avg U - (avg X)^2

def raw (c : Weights V) (T z : Vec V) :=
  ∑ i, T i * ∑ j, c i j * (z i-z j)^2

def penalty (c : Weights V) (T z : Vec V) :=
  ((∑ i, (z i-avg z)^2) + raw c T z) / Fintype.card V

/-- m is the number of distance layers, including the absorbing layer 0.
Two surfaces can lead to a paired last layer or a single center. -/
structure Channel (n m : ℕ) where
  ports : ℕ
  size : 2 ≤ m
  valid : (ports = 1 ∧ n=m) ∨ (ports = 2 ∧ (n=2*m ∨ n+1=2*m))

variable {n m : ℕ}

def order (c : Channel n m) : ℝ := (n:ℝ)/c.ports

def depth (c : Channel n m) (i : Fin n) : Fin m :=
  ⟨if c.ports = 1 then i.val else min i.val (n-1-i.val),by
    have := c.valid
    split <;> omega⟩

def left (c : Channel n m) (i : Fin m) : Fin n :=
  ⟨i.val,by have := c.valid; omega⟩

def right (c : Channel n m) (i : Fin m) : Fin n :=
  ⟨if c.ports=1 then i.val else n-1-i.val,by have := c.valid; split <;> omega⟩

def outlets (c : Channel n m) : Finset (Fin n) :=
  univ.filter (fun i => (depth c i).val=0)

def weight (c : Channel n m) (i : Fin m) : ℝ :=
  if i.val+1=m then order c-i.val else 1

def fold (c : Channel n m) (x : Row n) : Row m := fun i =>
  weight c i * (x (left c i)+x (right c i))/2

def lift (c : Channel n m) (y : Row m) : Row n := fun v =>
  y (depth c v)/weight c (depth c v)

def pull (c : Channel n m) (y : Row m) : Row n := fun v => y (depth c v)

def balanced (c : Channel n m) (x : Row n) : Prop :=
  ∀ v, v ∉ outlets c → x v = lift c (fold c x) v

def span (c : Channel n m) (i : Fin m) := order c - i.val

def clock (c : Channel n m) (i : Fin m) : ℝ :=
  i.val * (2*order c-1-i.val)/2

def grid (c : Channel n m) (lo : Fin m) : Grid m where
  lo := lo
  T := clock c
  bias := fun i => 7*(2*span c i-1)/6
  diag := fun i => (2*clock c i - span c i)/span c i
  upper := fun i j => 2+(clock c i+clock c j)/(span c i*(span c i-1))

def kern (i j : Fin m) : ℝ := ↑(min i.val j.val)

def integrate (y : Row m) : Row m := fun i => ∑ j, kern i j * y j

def load (c : Channel n m) (y : Row m) : Row m := fun i => weight c i + y i

def product (c : Channel n m) (y : Row m) : Row m := fun i => clock c i * y i

def cost (c : Channel n m) (y : Row m) := pair (product c (load c y)) (integrate (load c y))

def charge (c : Channel n m) (y : Row m) : Row m := fun i =>
  clock c i * integrate y i + integrate (product c y) i

def marginal (c : Channel n m) (y : Row m) := charge c (load c y)

def requested (c : Channel n m) (B : ℝ) := (pair (clock c) (weight c) + B)/order c

def lowerValue (c : Channel n m) (β B : ℝ) (y : Row m) :=
  2*(cost c y + β*B)/order c - (requested c B)^2

def Fits (c : Channel n m) (lo : Fin m) (K B : ℝ) (x : Row n) : Prop :=
  Mass x K ∧ (∀ i, depth c i < lo → x i=0) ∧
    ∃ X, Grounded (PorePath.path n) (outlets c) (fun i => 1+x i) X ∧ avg X = requested c B

def Wins (c : Channel n m) (lo : Fin m) (β K B : ℝ) (x : Row n) : Prop :=
  Fits c lo K B x ∧
  ∀ X U, Passage (PorePath.path n) (outlets c) β x X U →
    ∀ x', Fits c lo K B x' → ∀ Y W, Passage (PorePath.path n) (outlets c) β x' Y W →
      scatter X U ≤ scatter Y W

end
end SurfacePath
