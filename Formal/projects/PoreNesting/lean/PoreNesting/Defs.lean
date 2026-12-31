module

public import TreeBroom.Proof

@[expose] public section

namespace PoreNesting
open TreeRelease PoreCriterion
noncomputable section

variable {V : Type} [Fintype V]

/-- Hessian action of the normalized variance objective. -/
def operator (T : Weights V) (z : Vec V) : Vec V :=
  fun i => 2 * scale T * act T z i + 2 * Fintype.card V * act T (act T z) i

def field (T : Weights V) (h z : Vec V) : Vec V :=
  fun i => h i + operator T z i

/-- The general experiment allows a fixed linear term h. The original
transport experiment corresponds to h = score T after normalization. -/
def cost (T : Weights V) (h z : Vec V) : ℝ :=
  pair h z + scale T * pair z (act T z) +
    Fintype.card V * pair (act T z) (act T z)

def Best (T : Weights V) (h : Vec V) (s : ℝ) (z : Vec V) : Prop :=
  Mass z s ∧ ∀ y, Mass y s → cost T h z ≤ cost T h y

def Nested (T : Weights V) : Prop :=
  ∀ h : Vec V, ∀ s t : ℝ, 0 < s → s < t →
    ∀ x y, Best T h s x → Best T h t y → ∀ i, 0 < x i → 0 < y i

def Increasing (T : Weights V) : Prop :=
  ∀ h : Vec V, ∀ s t : ℝ, 0 < s → s < t →
    ∀ x y, Best T h s x → Best T h t y → ∀ i, x i ≤ y i

/-- The maximum of the potential of positive mass is reached on its support. -/
def Maximum (T : Weights V) : Prop :=
  ∀ (u : Vec V) (m : ℝ), Mass u m → 0 < m →
    ∀ i, ∃ j, 0 < u j ∧ operator T u i ≤ operator T u j

def Screen (T : Weights V) : Prop :=
  ∀ i j, i ≠ j → (Fintype.card V : ℝ)^2 * green T i j ≤ scale T

def normalize (K : ℝ) (x : Vec V) : Vec V :=
  fun i => x i / (1 + K / Fintype.card V)

def stage (V : Type) [Fintype V] (K : ℝ) : ℝ :=
  K / (1 + K / Fintype.card V)

def Progressive (c : Weights V) : Prop :=
  ∀ β K L : ℝ, 0 < β → 0 < K → K < L →
    ∀ x y, Minimizes c β K x → Minimizes c β L y →
    ∀ i, normalize K x i ≤ normalize L y i ∧ (0 < x i → x i < y i)

variable [DecidableEq V]

def spot (i : V) (s : ℝ) : Vec V := fun j => if j=i then s else 0

def Switch (T : Weights V) (i j : V) : Prop :=
  ∃ (h : Vec V) (s : ℝ), 0 < s ∧ s < 1 ∧
    Best T h s (spot i s) ∧ Best T h 1 (spot j 1)

def LeafTest (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ i, G.degree i = 1 →
    (Fintype.card V : ℝ) * (transmission G i - (Fintype.card V - 1 : ℝ)) ≤ 2*wiener G

end
end PoreNesting
