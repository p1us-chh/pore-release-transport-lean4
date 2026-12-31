module

public import PorePath.Proof

@[expose] public section

namespace PoreLimit
noncomputable section
open PoreCriterion PorePath Filter Topology

/-- A layer at distance a from either end. Only 2a < n is used. -/
def threshold (n a : ℕ) : ℝ :=
  if n-2*a ≤ 2 then 0 else
    -rim n 0 a / (rim n 1 a - rim n 0 a)

def depth (n i : ℕ) := min i (n-1-i)

def floorMass (s : ℕ) : ℝ := ((s:ℝ)-2)/4

/-- Length grows on one parity class, by adding sites in pairs. -/
def lengthAt (s a : ℕ) := 2*a+s

def Expansion (s : ℕ) (f : ℕ → ℝ) (v d : ℝ) : Prop :=
  Tendsto f atTop (𝓝 v) ∧
  Tendsto (fun a => (lengthAt s a:ℝ)*(f a-v)) atTop (𝓝 d)

def plateau (s : ℕ) (K : ℝ) (j : ℕ) : ℝ :=
  if s=1 then K else if j=0 ∨ j+1=s then (4*K-s+2)/8 else 1/4

def correction (s : ℕ) (K : ℝ) (j : ℕ) : ℝ :=
  if s=1 then 0 else if j=0 ∨ j+1=s then -3*K*(s-2:ℝ)/8 else 3*K/4

end
end PoreLimit
