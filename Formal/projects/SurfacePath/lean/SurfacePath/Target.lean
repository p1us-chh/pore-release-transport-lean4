module

public import SurfacePath.Defs

@[expose] public section
namespace SurfacePath
open PoreCriterion BoundaryBands

def GroundedCurvature : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (c : Weights V) (E : Finset V),
    Network c → E.Nonempty →
    ∀ β : ℝ, ∀ x : Vec V, (∃! P : Vec V × Vec V, Passage c E β x P.1 P.2) ∧
    ∀ T X U, Grounded c E (fun _ => 1) T → Passage c E β x X U →
      avg X = pair T (fun i => 1+x i) / Fintype.card V ∧
      ∀ y Y W, Passage c E β y Y W →
        let z := fun i => Y i - X i
        0 ≤ penalty c T z ∧
        (penalty c T z = 0 ↔ ∀ i, i ∉ E → y i = x i) ∧
        ∀ t : ℝ, ∀ Z A, Passage c E β (blend t x y) Z A →
          scatter Z A = (1-t)*scatter X U + t*scatter Y W - t*(1-t)*penalty c T z

/-- Exact equivalence to the ordered interval problem. K is the physical
capacity on the entire chain. B is the scaled excess in the prescribed mean.
lo = 0 allows storage on perfect sinks. lo = 1 rules it out. -/
def SurfacePathTarget : Prop :=
  GroundedCurvature ∧
  ∀ (n m : ℕ) (c : Channel n m) (lo : Fin m),
    let g := grid c lo
    let L := PorePath.path n
    let E := outlets c
    Network L ∧ E.Nonempty ∧
    Law g (cost c) (marginal c) ∧
    (∀ i j, Internal g i → Internal g j → i < j → threshold g j < threshold g i) ∧
    (∀ i, Internal g i → i.val+2=m →
      c.ports * threshold g i =
        if n+1=2*m then (28:ℝ)/(n*((n:ℝ)-2)-9)
        else c.ports * (7:ℝ)/(order c*(order c-1)-4)) ∧
    ∀ K B β : ℝ, 0 < K → 0 < β →
      let k := K/c.ports
      (∀ x X U, Passage L E β x X U →
        avg X = requested c (pair g.T (fold c x)) ∧
        let z := fun v => X v - pull c (integrate (load c (fold c x))) v
        scatter X U = lowerValue c β (pair g.T (fold c x)) (fold c x) +
          penalty L (pull c (clock c)) z ∧
        0 ≤ penalty L (pull c (clock c)) z ∧
        (penalty L (pull c (clock c)) z = 0 ↔ balanced c x)) ∧
      (∀ x, Wins c lo β K B x ↔
        Fits c lo K B x ∧ balanced c x ∧ Band g (fold c x)) ∧
      (∀ y, Best g (cost c) k B y → Wins c lo β K B (lift c y) ∧ fold c (lift c y) = y) ∧
      (∀ x y, Wins c lo β K B x → Wins c lo β K B y →
        fold c x = fold c y ∧ ∀ v, v ∉ E → x v = y v) ∧
      (∀ x, Wins c lo β K B x →
        ∃ a b, lo ≤ a ∧ Block (fold c x) a b ∧ fold c x = formula g k B a b) ∧
      (∀ i : Fin m, i.val+1=m →
        ((∃ x, Fits c lo K B x) ↔ g.T lo*k ≤ B ∧ B ≤ g.T i*k) ∧
        ((∃ x, Wins c lo β K B x) ↔ g.T lo*k ≤ B ∧ B ≤ g.T i*k))

end SurfacePath
