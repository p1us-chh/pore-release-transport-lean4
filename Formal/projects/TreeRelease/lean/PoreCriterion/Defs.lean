module

public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace PoreCriterion
noncomputable section

/- PoreNetwork definitions, extended to real conductances. -/
open Finset

abbrev Vec (V : Type) := V → ℝ
abbrev Weights (V : Type) := V → V → ℝ
variable {V : Type} [Fintype V]

/-- Each nontrivial cut has a positive edge. Loops have no effect. -/
def Network (c : Weights V) : Prop :=
  (∀ i j, 0 ≤ c i j) ∧ (∀ i j, c i j = c j i) ∧
  ∀ s : Finset V, s.Nonempty → s ≠ univ →
    ∃ i ∈ s, ∃ j ∉ s, 0 < c i j

def lap (c : Weights V) (z : Vec V) (i : V) : ℝ :=
  ∑ j, c i j * (z i - z j)

def pair (u z : Vec V) : ℝ := ∑ i, u i * z i

def Mass (x : Vec V) (K : ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = K

def Grounded (c : Weights V) (s : Finset V) (π t : Vec V) : Prop :=
  (∀ i ∈ s, t i = 0) ∧ (∀ i ∉ s, lap c t i = π i)

/-- The outlet is perfect. Matrices have the outlet as the first index. -/
def Response (c : Weights V) (f : Vec V) (M : Weights V) : Prop :=
  ∀ j, Grounded c {j} f (M j)

/-- The reduced forcing for the second raw moment. β is the mean bound lifetime.
The effective capacity x already includes the binding scale. -/
def forcing (β : ℝ) (x m : Vec V) : Vec V :=
  fun i => 2 * ((1 + x i) * m i + β * x i)

def Moments (c : Weights V) (β : ℝ) (x : Vec V) (X U : Weights V) : Prop :=
  Response c (fun i => 1 + x i) X ∧ ∀ j, Grounded c {j} (forcing β x (X j)) (U j)

def readAt (X : Weights V) (j : V) : ℝ := (∑ i, X j i) / Fintype.card V

def mean (X : Weights V) : ℝ := (∑ j, readAt X j) / Fintype.card V

def variance (X U : Weights V) : ℝ := mean U - (mean X)^2

def stored (β K : ℝ) (x : Vec V) (X : Weights V) : ℝ :=
  β + (∑ j, pair x (X j)) / ((Fintype.card V : ℝ) * K)

def energy (c : Weights V) (u : Vec V) : ℝ := pair u (lap c u)

def scale (T : Weights V) : ℝ := ∑ j, readAt T j

def offset (X Y : Weights V) : Vec V := fun j => readAt X j - readAt Y j

def departure (T X : Weights V) (K : ℝ) : Vec V :=
  fun j => (1+K/Fintype.card V) * readAt T j - readAt X j

def blend (t : ℝ) (x y : Vec V) : Vec V := fun i => (1-t)*x i + t*y i

def curvature (c T : Weights V) (d : Vec V) : ℝ :=
  (2 / (Fintype.card V : ℝ)^2) *
    (scale T * energy c d + Fintype.card V * pair d d)

def uniform (V : Type) [Fintype V] (K : ℝ) : Vec V :=
  fun _ => K / Fintype.card V

def Flat (y : Vec V) : Prop := ∀ i j, y i = y j

/-- The Green matrix is reconstructed from the empty-pore first moments. -/
def green (T : Weights V) : Weights V :=
  fun i j => (readAt T i - T i j) / Fintype.card V

def act (T : Weights V) (x : Vec V) : Vec V := fun i => pair (green T i) x

def score (T : Weights V) : Vec V := fun i => ∑ j, T j i * (T j i + readAt T j)

def centrality (G : Weights V) : Vec V :=
  fun i => ∑ j, (G i j ^ 2 - 3 * G i j * G j j)

/-- Tangent gradient, before multiplication by 2/n². -/
def price (T : Weights V) (K : ℝ) (x : Vec V) : Vec V :=
  fun i => (1+K/Fintype.card V) * score T i + 2 * scale T * act T x i +
    2 * Fintype.card V * act T (act T x) i

def supportTest (x f : Vec V) : Prop := ∀ i j, 0 < x i → f i ≤ f j

def Minimizes (c : Weights V) (β K : ℝ) (x : Vec V) : Prop :=
  Mass x K ∧ ∀ X U, Moments c β x X U →
    ∀ y, Mass y K → ∀ Y W, Moments c β y Y W → variance X U ≤ variance Y W

/-- Concrete separation witnesses on complete, weighted, two-block graphs.
The first block consists of vertices with numeric label below 2. -/
def blocks (n : ℕ) (a b d : ℝ) : Weights (Fin n) :=
  fun i j => if i=j then 0 else
    if i.val < 2 then (if j.val < 2 then a else d)
    else (if j.val < 2 then d else b)

def four : Weights (Fin 4) := blocks 4 (5/60) (2/60) (10/60)
def five : Weights (Fin 5) := blocks 5 (9/288) (16/288) (24/288)

end
end PoreCriterion
