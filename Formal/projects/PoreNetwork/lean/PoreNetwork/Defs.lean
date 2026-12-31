module

public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

namespace PoreNetwork
open Finset

abbrev Vec (V : Type) := V → ℚ
abbrev Weights (V : Type) := V → V → ℚ
variable {V : Type} [Fintype V]

/-- Each nontrivial cut has a positive edge. Loops have no effect. -/
def Network (c : Weights V) : Prop :=
  (∀ i j, 0 ≤ c i j) ∧ (∀ i j, c i j = c j i) ∧
  ∀ s : Finset V, s.Nonempty → s ≠ univ →
    ∃ i ∈ s, ∃ j ∉ s, 0 < c i j

def lap (c : Weights V) (z : Vec V) (i : V) : ℚ :=
  ∑ j, c i j * (z i - z j)

def pair (u z : Vec V) : ℚ := ∑ i, u i * z i

def Mass (x : Vec V) (K : ℚ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = K

def Grounded (c : Weights V) (s : Finset V) (π t : Vec V) : Prop :=
  (∀ i ∈ s, t i = 0) ∧ (∀ i ∉ s, lap c t i = π i)

/-- The outlet is perfect. Matrices have the outlet as the first index. -/
def Response (c : Weights V) (f : Vec V) (M : Weights V) : Prop :=
  ∀ j, Grounded c {j} f (M j)

/-- The reduced forcing for the second raw moment. β is the mean bound lifetime.
The effective capacity x already includes the binding scale. -/
def forcing (β : ℚ) (x m : Vec V) : Vec V :=
  fun i => 2 * ((1 + x i) * m i + β * x i)

def Moments (c : Weights V) (β : ℚ) (x : Vec V) (X U : Weights V) : Prop :=
  Response c (fun i => 1 + x i) X ∧ ∀ j, Grounded c {j} (forcing β x (X j)) (U j)

def readAt (X : Weights V) (j : V) : ℚ := (∑ i, X j i) / Fintype.card V

def mean (X : Weights V) : ℚ := (∑ j, readAt X j) / Fintype.card V

def variance (X U : Weights V) : ℚ := mean U - (mean X)^2

def stored (β K : ℚ) (x : Vec V) (X : Weights V) : ℚ :=
  β + (∑ j, pair x (X j)) / ((Fintype.card V : ℚ) * K)

def energy (c : Weights V) (u : Vec V) : ℚ := pair u (lap c u)

def scale (T : Weights V) : ℚ := ∑ j, readAt T j

def offset (X Y : Weights V) : Vec V := fun j => readAt X j - readAt Y j

def departure (T X : Weights V) (K : ℚ) : Vec V :=
  fun j => (1+K/Fintype.card V) * readAt T j - readAt X j

def blend (t : ℚ) (x y : Vec V) : Vec V := fun i => (1-t)*x i + t*y i

def curvature (c T : Weights V) (d : Vec V) : ℚ :=
  (2 / (Fintype.card V : ℚ)^2) *
    (scale T * energy c d + Fintype.card V * pair d d)

end PoreNetwork
