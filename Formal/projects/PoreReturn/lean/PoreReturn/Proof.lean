module

public import PoreReturn.Target
import Mathlib.Tactic

@[expose] public section

namespace PoreReturn
noncomputable section
open PoreCriterion TreeRelease SimpleGraph Finset

variable {n : ℕ}

/- A certificate uses integers only. Its first block records a grounded
response T/D, row sums, the scaled Green matrix and two price coefficients.
The second block records a chain of rays (a,v) with b = sum v. -/

abbrev ZMat (n : ℕ) := Fin n → Fin n → ℤ
abbrev ZVec (n : ℕ) := Fin n → ℤ

structure Data (n : ℕ) where
  D : ℤ
  T : ZMat n
  R : ZVec n
  G : ZMat n
  F : ZVec n
  H : ZMat n

structure Point (n : ℕ) where
  a : ℤ
  b : ℤ
  v : ZVec n
  low : ℤ

abbrev Correct (A : ZMat n) (d : ℤ) (P : Data n) : Prop :=
  0 < P.D ∧
  (∀ i, P.T i i = 0) ∧
  (∀ i j, i ≠ j →
    (∑ k, A i k * (P.T j i-P.T j k)) = P.D) ∧
  (∀ i, P.R i = ∑ j, P.T i j) ∧
  (∀ i j, P.G i j = P.R i - n*P.T i j) ∧
  (∀ i, P.F i = n * ∑ j, P.T j i * (n*P.T j i + P.R j)) ∧
  (∀ i j, P.H i j = 2 * (((∑ k, P.R k)+n*P.D*d) * P.G i j +
    ∑ k, P.G i k * P.G k j))

def tariff (P : Data n) (v : Point n) (i : Fin n) : ℤ :=
  (n*v.a+v.b)*P.F i + ∑ j, P.H i j * v.v j

abbrev Valid (P : Data n) (v : Point n) : Prop :=
  0 ≤ v.a ∧ 0 ≤ v.b ∧ (∀ i, 0 ≤ v.v i) ∧
  (∑ i, v.v i) = v.b ∧ ∀ i, v.low ≤ tariff P v i

abbrev Faces (P : Data n) (u v : Point n) : Prop :=
  0 < u.a ∧ 0 < u.a*v.b - v.a*u.b ∧
  (∀ i, 0 < u.v i ∨ 0 < v.v i →
    tariff P u i = u.low ∧ tariff P v i = v.low)

abbrev Start (s : ℤ × ℤ) (u v : Point n) (i : Fin n) : Prop :=
  (s.1*u.a ≤ s.2*u.b ∧ 0 < v.v i) ∨
  (s.2*v.b ≤ s.1*v.a ∧ u.v i = 0 ∧ v.v i = 0)

abbrev Sign (R : Rule n) (u v : Point n) : Prop :=
  ∀ i, 0 < (R.enter i).2 ∧
    ((i.val ≠ 0 → Start (R.enter i) u v i) ∧
    (i.val = 0 →
      ((v.a = R.peak.2 ∧ v.b = R.peak.1 ∧ u.v i = u.b ∧ v.v i = v.b) ∨
       (u.a = R.peak.2 ∧ u.b = R.peak.1 ∧ v.a = R.leave.2 ∧ v.b = R.leave.1 ∧
         u.v i = u.b ∧ v.v i = 0) ∨
       (R.leave.1*u.a ≤ R.leave.2*u.b ∧ Start (R.enter i) u v i))))

abbrev Certified (P : Data n) (R : Rule n) (w : Fin 9 → Point n) : Prop :=
  0 < R.peak.1 ∧ 0 < R.peak.2 ∧ 0 < R.leave.2 ∧
  R.peak.1*R.leave.2 < R.leave.1*R.peak.2 ∧
  (∀ i : Fin n, i.val = 0 → R.leave.1*(R.enter i).2 < (R.enter i).1*R.leave.2) ∧
  (w 0).b = 0 ∧ (w 8).a = 0 ∧ 0 < (w 8).b ∧
  (∀ j, Valid P (w j)) ∧
  (∀ j : Fin 8, Faces P (w j.castSucc) (w j.succ) ∧ Sign R (w j.castSucc) (w j.succ))

def treeEdge (i j : Fin 12) : ℤ := if broom.Adj i j then 1 else 0

def unitData : Data 12 where
  D := 1
  T := ![
    ![0,11,21,30,38,39,39,39,39,39,39,39],
    ![1,0,10,19,27,28,28,28,28,28,28,28],
    ![3,2,0,9,17,18,18,18,18,18,18,18],
    ![6,5,3,0,8,9,9,9,9,9,9,9],
    ![10,9,7,4,0,1,1,1,1,1,1,1],
    ![21,20,18,15,11,0,12,12,12,12,12,12],
    ![21,20,18,15,11,12,0,12,12,12,12,12],
    ![21,20,18,15,11,12,12,0,12,12,12,12],
    ![21,20,18,15,11,12,12,12,0,12,12,12],
    ![21,20,18,15,11,12,12,12,12,0,12,12],
    ![21,20,18,15,11,12,12,12,12,12,0,12],
    ![21,20,18,15,11,12,12,12,12,12,12,0]]
  R := ![373,253,157,85,37,157,157,157,157,157,157,157]
  G := ![
    ![373,241,121,13,-83,-95,-95,-95,-95,-95,-95,-95],
    ![241,253,133,25,-71,-83,-83,-83,-83,-83,-83,-83],
    ![121,133,157,49,-47,-59,-59,-59,-59,-59,-59,-59],
    ![13,25,49,85,-11,-23,-23,-23,-23,-23,-23,-23],
    ![-83,-71,-47,-11,37,25,25,25,25,25,25,25],
    ![-95,-83,-59,-23,25,157,13,13,13,13,13,13],
    ![-95,-83,-59,-23,25,13,157,13,13,13,13,13],
    ![-95,-83,-59,-23,25,13,13,157,13,13,13,13],
    ![-95,-83,-59,-23,25,13,13,13,157,13,13,13],
    ![-95,-83,-59,-23,25,13,13,13,13,157,13,13],
    ![-95,-83,-59,-23,25,13,13,13,13,13,157,13],
    ![-95,-83,-59,-23,25,13,13,13,13,13,13,157]]
  F := ![761748,762324,780756,830868,923028,953556,953556,953556,953556,953556,953556,953556]
  H := ![
    ![2059152,1422672,764880,120336,-479856,-555312,-555312,-555312,-555312,-555312,-555312,-555312],
    ![1422672,1401360,778128,164688,-407856,-479856,-479856,-479856,-479856,-479856,-479856,-479856],
    ![764880,778128,801168,249936,-267312,-332400,-332400,-332400,-332400,-332400,-332400,-332400],
    ![120336,164688,249936,369168,-65136,-119856,-119856,-119856,-119856,-119856,-119856,-119856],
    ![-479856,-407856,-267312,-65136,188304,147408,147408,147408,147408,147408,147408,147408],
    ![-555312,-479856,-332400,-119856,147408,721680,103056,103056,103056,103056,103056,103056],
    ![-555312,-479856,-332400,-119856,147408,103056,721680,103056,103056,103056,103056,103056],
    ![-555312,-479856,-332400,-119856,147408,103056,103056,721680,103056,103056,103056,103056],
    ![-555312,-479856,-332400,-119856,147408,103056,103056,103056,721680,103056,103056,103056],
    ![-555312,-479856,-332400,-119856,147408,103056,103056,103056,103056,721680,103056,103056],
    ![-555312,-479856,-332400,-119856,147408,103056,103056,103056,103056,103056,721680,103056],
    ![-555312,-479856,-332400,-119856,147408,103056,103056,103056,103056,103056,103056,721680]]

def unitChain : Fin 9 → Point 12 := ![
  ⟨1,0,![0,0,0,0,0,0,0,0,0,0,0,0],9140976⟩,
  ⟨92,1,![1,0,0,0,0,0,0,0,0,0,0,0],843790692⟩,
  ⟨3,1,![0,1,0,0,0,0,0,0,0,0,0,0],29607348⟩,
  ⟨175,64,![0,64,0,0,0,0,0,0,0,0,0,0],1739356176⟩,
  ⟨314,133,![0,116,17,0,0,0,0,0,0,0,0,0],3149611860⟩,
  ⟨2427675,2786031,![33263,974603,1778165,0,0,0,0,0,0,0,0,0],27128689270380⟩,
  ⟨683246315,1880067808,![67944086,363335578,613223690,835564454,0,0,0,0,0,0,0,0],8904081634255056⟩,
  ⟨7594967961,121120782946,![8046263664,14254265900,19490232264,24130399860,55199621258,0,0,0,0,0,0,0],189860134105819704⟩,
  ⟨0,212260398478,![15641231625,21849233861,27085200225,31725367821,62794589219,7594967961,7594967961,7594967961,7594967961,7594967961,7594967961,7594967961],189860134105819704⟩]

set_option maxHeartbeats 1600000 in
lemma unitTables : Correct treeEdge 0 unitData := by decide

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
lemma unitChecks : Certified unitData unitRule unitChain := by decide

def sixData : Data 6 where
  D := 120
  T := ![
    ![0,300,780,825,905,929],
    ![60,0,480,525,605,629],
    ![300,240,0,45,125,149],
    ![345,285,45,0,80,104],
    ![505,445,205,160,0,24],
    ![625,565,325,280,120,0]]
  R := ![3739,2299,859,859,1339,1915]
  G := ![
    ![3739,1939,-941,-1211,-1691,-1835],
    ![1939,2299,-581,-851,-1331,-1475],
    ![-941,-581,859,589,109,-35],
    ![-1211,-851,589,859,379,235],
    ![-1691,-1331,109,379,1339,1195],
    ![-1835,-1475,-35,235,1195,1915]]
  F := ![46288290,46361730,65317890,68726370,75056610,77536290]
  H := ![
    ![134969880,79181400,-33294120,-44355480,-65079960,-71421720],
    ![79181400,78732120,-21301800,-31196760,-49847640,-55567320],
    ![-33294120,-21301800,23557080,18327720,7971240,4739880],
    ![-44355480,-31196760,18327720,25863960,17062680,14297880],
    ![-65079960,-49847640,7971240,17062680,45499800,44393880],
    ![-71421720,-55567320,4739880,14297880,44393880,63557400]]

def sixChain : Fin 9 → Point 6 := ![
  ⟨1,0,![0,0,0,0,0,0],277729740⟩,
  ⟨4299,34,![34,0,0,0,0,0],1200122930040⟩,
  ⟨29,34,![0,34,0,0,0,0],12320131920⟩,
  ⟨782,1097,![0,1097,0,0,0,0],354757190610⟩,
  ⟨284077,402242,![0,400152,2090,0,0,0],129130736558160⟩,
  ⟨1280231245,5269577320,![419506991,2870294567,1979775762,0,0,0],817457872648074540⟩,
  ⟨17548732193,84910495828,![7402092163,43392916939,31228231672,0,2887255054,0],12011518952425072500⟩,
  ⟨148709562372,1134456955222,![116919480060,500374931892,370550766027,37747996331,108863780912,0],128117793780699766620⟩,
  ⟨0,2026714329454,![265629042432,649084494264,519260328399,186457558703,257573343284,148709562372],128117793780699766620⟩]

set_option maxHeartbeats 1600000 in
lemma sixTables : Correct sixEdge 0 sixData := by decide

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
lemma sixChecks : Certified sixData sixRule sixChain := by decide

def plusData : Data 12 where
  D := 1
  T := ![
    ![0,11,21,30,38,39,39,39,39,39,39,39],
    ![1,0,10,19,27,28,28,28,28,28,28,28],
    ![3,2,0,9,17,18,18,18,18,18,18,18],
    ![6,5,3,0,8,9,9,9,9,9,9,9],
    ![10,9,7,4,0,1,1,1,1,1,1,1],
    ![21,20,18,15,11,0,12,12,12,12,12,12],
    ![21,20,18,15,11,12,0,12,12,12,12,12],
    ![21,20,18,15,11,12,12,0,12,12,12,12],
    ![21,20,18,15,11,12,12,12,0,12,12,12],
    ![21,20,18,15,11,12,12,12,12,0,12,12],
    ![21,20,18,15,11,12,12,12,12,12,0,12],
    ![21,20,18,15,11,12,12,12,12,12,12,0]]
  R := ![373,253,157,85,37,157,157,157,157,157,157,157]
  G := ![
    ![373,241,121,13,-83,-95,-95,-95,-95,-95,-95,-95],
    ![241,253,133,25,-71,-83,-83,-83,-83,-83,-83,-83],
    ![121,133,157,49,-47,-59,-59,-59,-59,-59,-59,-59],
    ![13,25,49,85,-11,-23,-23,-23,-23,-23,-23,-23],
    ![-83,-71,-47,-11,37,25,25,25,25,25,25,25],
    ![-95,-83,-59,-23,25,157,13,13,13,13,13,13],
    ![-95,-83,-59,-23,25,13,157,13,13,13,13,13],
    ![-95,-83,-59,-23,25,13,13,157,13,13,13,13],
    ![-95,-83,-59,-23,25,13,13,13,157,13,13,13],
    ![-95,-83,-59,-23,25,13,13,13,13,157,13,13],
    ![-95,-83,-59,-23,25,13,13,13,13,13,157,13],
    ![-95,-83,-59,-23,25,13,13,13,13,13,13,157]]
  F := ![761748,762324,780756,830868,923028,953556,953556,953556,953556,953556,953556,953556]
  H := ![
    ![2086008,1440024,773592,121272,-485832,-562152,-562152,-562152,-562152,-562152,-562152,-562152],
    ![1440024,1419576,787704,166488,-412968,-485832,-485832,-485832,-485832,-485832,-485832,-485832],
    ![773592,787704,812472,253464,-270696,-336648,-336648,-336648,-336648,-336648,-336648,-336648],
    ![121272,166488,253464,375288,-65928,-121512,-121512,-121512,-121512,-121512,-121512,-121512],
    ![-485832,-412968,-270696,-65928,190968,149208,149208,149208,149208,149208,149208,149208],
    ![-562152,-485832,-336648,-121512,149208,732984,103992,103992,103992,103992,103992,103992],
    ![-562152,-485832,-336648,-121512,149208,103992,732984,103992,103992,103992,103992,103992],
    ![-562152,-485832,-336648,-121512,149208,103992,103992,732984,103992,103992,103992,103992],
    ![-562152,-485832,-336648,-121512,149208,103992,103992,103992,732984,103992,103992,103992],
    ![-562152,-485832,-336648,-121512,149208,103992,103992,103992,103992,732984,103992,103992],
    ![-562152,-485832,-336648,-121512,149208,103992,103992,103992,103992,103992,732984,103992],
    ![-562152,-485832,-336648,-121512,149208,103992,103992,103992,103992,103992,103992,732984]]

def plusChain : Fin 9 → Point 12 := ![
  ⟨1,0,![0,0,0,0,0,0,0,0,0,0,0,0],9140976⟩,
  ⟨747,8,![8,0,0,0,0,0,0,0,0,0,0,0],6851091120⟩,
  ⟨23,8,![0,8,0,0,0,0,0,0,0,0,0,0],227856624⟩,
  ⟨355,128,![0,128,0,0,0,0,0,0,0,0,0,0],3526783440⟩,
  ⟨105,40,![0,38,2,0,0,0,0,0,0,0,0,0],1046540496⟩,
  ⟨5095305,5760648,![76024,2015278,3669346,0,0,0,0,0,0,0,0,0],56863434880080⟩,
  ⟨91324236,246955184,![9110647,47796545,80504545,109543447,0,0,0,0,0,0,0,0],1186305546320448⟩,
  ⟨2104189489,32316614056,![2154295098,3809409020,5204695920,6438646638,14709567380,0,0,0,0,0,0,0],51491739107604432⟩,
  ⟨0,57566887924,![4258484587,5913598509,7308885409,8542836127,16813756869,2104189489,2104189489,2104189489,2104189489,2104189489,2104189489,2104189489],51491739107604432⟩]

set_option maxHeartbeats 1600000 in
lemma plusTables : Correct treeEdge 3 plusData := by decide

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 4096 in
lemma plusChecks : Certified plusData shiftedRule plusChain := by decide

/- Soundness of the integer coefficients. -/

namespace Data

def meanTable (P : Data n) : Weights (Fin n) := fun j i => P.T j i / (P.D:ℝ)
def conductance (A : ZMat n) : Weights (Fin n) := fun i j => A i j

variable {P : Data n} {A : ZMat n} {d : ℤ} [NeZero n]

omit [NeZero n] in
lemma grounded (h : Correct A d P) :
    Response (conductance A) (fun _ => 1) P.meanTable := by
  obtain ⟨hp,h0,hf,_⟩ := h
  intro j
  constructor
  · intro i hi
    rw [mem_singleton.mp hi]
    simp [meanTable,h0]
  · intro i hi
    have he := congrArg (fun a : ℤ => (a:ℝ)) (hf i j (by simpa using hi))
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_sub] at he
    unfold lap conductance meanTable
    simp only [← sub_div,← mul_div_assoc,← sum_div]
    rw [he,div_self (Int.cast_pos.mpr hp).ne']

lemma row (h : Correct A d P) (i : Fin n) :
    (P.R i:ℝ) = (n:ℝ)*P.D*readAt P.meanTable i := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : 0 < (P.D:ℝ) := Int.cast_pos.mpr h.1
  rw [h.2.2.2.1 i,readAt,Fintype.card_fin,Int.cast_sum]
  simp only [meanTable,← sum_div]
  field_simp

lemma total (h : Correct A d P) :
    ((∑ i, P.R i : ℤ):ℝ) = (n:ℝ)*P.D*scale P.meanTable := by
  simp only [Int.cast_sum,row h,scale,mul_sum]

lemma kernel (h : Correct A d P) (i j : Fin n) :
    (P.G i j:ℝ) = (n:ℝ)^2*P.D*green P.meanTable i j := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : 0 < (P.D:ℝ) := Int.cast_pos.mpr h.1
  rw [h.2.2.2.2.1 i j,Int.cast_sub,Int.cast_mul,Int.cast_natCast,row h,
    green,Fintype.card_fin]
  have he : (P.T i j:ℝ) = P.D*P.meanTable i j := by
    unfold meanTable
    field_simp
  rw [he]
  field_simp

lemma scores (h : Correct A d P) (i : Fin n) :
    (P.F i:ℝ) = (n:ℝ)^2*(P.D:ℝ)^2*score P.meanTable i := by
  have hd : 0 < (P.D:ℝ) := Int.cast_pos.mpr h.1
  rw [h.2.2.2.2.2.1 i,Int.cast_mul,Int.cast_natCast,Int.cast_sum,score,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Int.cast_mul,Int.cast_add,Int.cast_natCast,row h]
  have he : (P.T j i:ℝ) = P.D*P.meanTable j i := by
    unfold meanTable
    field_simp
  rw [he]
  ring

lemma action (h : Correct A d P) (x : Vec (Fin n)) (i : Fin n) :
    (∑ j, (P.G i j : ℝ)*x j) = (n:ℝ)^2*P.D*act P.meanTable x i := by
  simp only [kernel h,act,pair,mul_sum,mul_assoc]

lemma linear (h : Correct A d P) (x : Vec (Fin n)) (i : Fin n) :
    (∑ j, (P.H i j:ℝ)*x j) = (n:ℝ)^3*(P.D:ℝ)^2*
      (2*(scale P.meanTable+d)*act P.meanTable x i + 2*n*act P.meanTable (act P.meanTable x) i) := by
  have hs : (∑ j, (∑ k, (P.G i k:ℝ)*P.G k j)*x j) =
      ((n:ℝ)^2*P.D)^2*act P.meanTable (act P.meanTable x) i := by
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum,action h x]
    have hx : (∑ k, (P.G i k:ℝ)*((n:ℝ)^2*P.D*act P.meanTable x k)) =
        (n:ℝ)^2*P.D*∑ k, (P.G i k:ℝ)*act P.meanTable x k := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [hx,action h]
    ring
  have he (j : Fin n) : (P.H i j:ℝ)*x j =
      2 * ((((n:ℝ)*P.D*scale P.meanTable+n*P.D*d)*((P.G i j:ℝ)*x j)) +
        (∑ k, (P.G i k:ℝ)*P.G k j)*x j) := by
    rw [h.2.2.2.2.2.2 i j,Int.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_add,total h]
    push_cast
    ring
  simp_rw [he]
  rw [← mul_sum,sum_add_distrib,← mul_sum,action h,hs]
  ring

lemma repriced (h : Correct A d P) (v : Point n) (i : Fin n) :
    (tariff P v i:ℝ) =
    (n:ℝ)^3*(P.D:ℝ)^2*(
      (v.a + (v.b:ℝ)/n)*score P.meanTable i +
      2*(scale P.meanTable+d)*act P.meanTable (fun j => v.v j) i +
      2*n*act P.meanTable (act P.meanTable (fun j => v.v j)) i) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold tariff
  push_cast
  rw [scores h,linear h (fun j => v.v j)]
  field_simp
  ring

end Data

def joint {n : ℕ} (p q : ℝ) (x y : Vec (Fin n)) : Vec (Fin n) :=
  fun i => p*x i+q*y i

lemma joint_action (T : Weights (Fin n)) (p q : ℝ) (x y : Vec (Fin n)) :
    act T (joint p q x y) = joint p q (act T x) (act T y) := by
  funext i
  unfold act joint pair
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def loads (p q : ℝ) (u v : Point n) : Vec (Fin n) :=
  joint p q (fun j => u.v j) (fun j => v.v j)

variable {P : Data n} {u v : Point n} {d : ℤ} {A : ZMat n} {K p q : ℝ}
  {R : Rule n}

lemma interpolation [NeZero n] (h : Correct A d P)
    (ha : p*u.a+q*v.a=1) (hb : p*u.b+q*v.b=K) (i : Fin n) :
    (n:ℝ)^3*(P.D:ℝ)^2*adjusted P.meanTable d K (loads p q u v) i =
      p*tariff P u i + q*tariff P v i := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [adjusted,price,Fintype.card_fin,Data.repriced h,Data.repriced h,loads]
  simp only [joint_action]
  unfold joint
  rw [← hb]
  conv_lhs => arg 2; arg 1; arg 1; arg 1; arg 1; arg 1; rw [← ha]
  field_simp
  ring

/- Cover every positive budget with exactly one half-open segment. -/

def Between (u v : Point n) (K : ℝ) : Prop :=
  (u.b:ℝ) < u.a*K ∧ (v.a:ℝ)*K ≤ v.b

structure Mix (u v : Point n) (K p q : ℝ) : Prop where
  left : 0 ≤ p
  right : 0 < q
  unit : p*u.a + q*v.a = 1
  mass : p*u.b + q*v.b = K

lemma locate {w : Fin 9 → Point n} (hw : Certified P R w) (hk : 0 < K) :
    ∃ j : Fin 8, Between (w j.castSucc) (w j.succ) K := by
  classical
  obtain ⟨_,_,_,_,_,hstart,hend,hpos,hv,hf⟩ := hw
  let s := univ.filter fun i => ((w i).b:ℝ) < (w i).a*K
  have hz : 0 ∈ s := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [hstart,Int.cast_zero]
    have hh : 0 < (w 0).a := (hf 0).1.1
    exact mul_pos (Int.cast_pos.mpr hh) hk
  obtain ⟨i,hi,hm⟩ := exists_max_image s Fin.val ⟨0,hz⟩
  have hu := (mem_filter.mp hi).2
  have hi8 : i.val < 8 := by
    by_contra! h
    have he : i = 8 := Fin.ext (show i.val = 8 by omega)
    rw [he,hend,Int.cast_zero,zero_mul] at hu
    exact hu.not_ge (Int.cast_pos.mpr hpos).le
  let j : Fin 8 := ⟨i.val,hi8⟩
  have hj : j.castSucc = i := Fin.ext rfl
  refine ⟨j,?_⟩
  rw [Between,hj]
  refine ⟨hu,?_⟩
  by_contra! hy
  have hh := hm j.succ (mem_filter.mpr ⟨mem_univ _,hy⟩)
  rw [Fin.val_succ] at hh
  exact (Nat.lt_succ_self i.val).not_ge hh

lemma mix_exists (hf : Faces P u v) (hb : Between u v K) :
    ∃ p q, Mix u v K p q := by
  let D := (u.a:ℝ)*v.b-v.a*u.b
  have hd : 0 < D := by unfold D; exact_mod_cast hf.2.1
  refine ⟨(v.b-v.a*K)/D,(u.a*K-u.b)/D,div_nonneg (sub_nonneg.mpr hb.2) hd.le,
    div_pos (sub_pos.mpr hb.1) hd,?_,?_⟩
  · field_simp
    unfold D
    ring
  · field_simp
    unfold D
    ring

lemma mix_mass (hu : Valid P u) (hv : Valid P v) (hm : Mix u v K p q) :
    Mass (loads p q u v) K := by
  constructor
  · intro i
    exact add_nonneg (mul_nonneg hm.left (Int.cast_nonneg (hu.2.2.1 i)))
      (mul_nonneg hm.right.le (Int.cast_nonneg (hv.2.2.1 i)))
  · unfold loads joint
    rw [sum_add_distrib,← mul_sum,← mul_sum,← Int.cast_sum,← Int.cast_sum,
      hu.2.2.2.1,hv.2.2.2.1,hm.mass]

lemma mix_optimal [NeZero n] (h : Correct A d P) (hu : Valid P u) (hv : Valid P v)
    (hf : Faces P u v) (hm : Mix u v K p q) :
    supportTest (loads p q u v) (adjusted P.meanTable d K (loads p q u v)) := by
  intro i j hi
  have hp : 0 < u.v i ∨ 0 < v.v i := by
    by_contra! hn
    have he := le_antisymm hn.1 (hu.2.2.1 i)
    have he' := le_antisymm hn.2 (hv.2.2.1 i)
    simp [loads,joint,he,he'] at hi
  obtain ⟨h1,h2⟩ := hf.2.2 i hp
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : 0 < (P.D:ℝ) := Int.cast_pos.mpr h.1
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^3*(P.D:ℝ)^2 by positivity)
  rw [interpolation h hm.unit hm.mass,interpolation h hm.unit hm.mass,h1,h2]
  exact add_le_add (mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hu.2.2.2.2 j)) hm.left)
    (mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hv.2.2.2.2 j)) hm.right.le)

/- Recover the strict support, with tie conventions at the knots. -/

lemma cut_before {s : ℤ × ℤ} (hs : 0 < s.2) (hf : Faces P u v)
    (hb : Between u v K) (he : s.1*u.a ≤ s.2*u.b) : cut s < K := by
  have hh : 0 < (s.2:ℝ) := Int.cast_pos.mpr hs
  have ha : 0 < (u.a:ℝ) := Int.cast_pos.mpr hf.1
  have he' : (s.1:ℝ)*u.a ≤ s.2*u.b := by exact_mod_cast he
  apply (div_lt_iff₀ hh).mpr
  apply lt_of_mul_lt_mul_right _ ha.le
  linarith only [he',mul_lt_mul_of_pos_left hb.1 hh]

lemma cut_after {s : ℤ × ℤ} (hs : 0 < s.2) (hv : Valid P v) (hf : Faces P u v)
    (hb : Between u v K) (he : s.2*v.b ≤ s.1*v.a) : K ≤ cut s := by
  have hh : 0 < (s.2:ℝ) := Int.cast_pos.mpr hs
  have ha : 0 < (v.a:ℝ) := by
    apply Int.cast_pos.mpr
    by_contra! ha
    have ha' := le_antisymm ha hv.1
    rw [ha',mul_zero] at he
    have hb' := le_antisymm (nonpos_of_mul_nonpos_right he hs) hv.2.1
    have hd := hf.2.1
    simp [ha',hb'] at hd
  have he' : (s.2:ℝ)*v.b ≤ s.1*v.a := by exact_mod_cast he
  apply (le_div_iff₀ hh).mpr
  apply le_of_mul_le_mul_right _ ha
  linarith only [he',mul_le_mul_of_nonneg_left hb.2 hh.le]

lemma start_iff {s : ℤ × ℤ} {i : Fin n} (hs : 0 < s.2) (hu : Valid P u) (hv : Valid P v)
    (hf : Faces P u v) (hb : Between u v K) (hm : Mix u v K p q)
    (ha : Start s u v i) : 0 < loads p q u v i ↔ cut s < K := by
  rcases ha with ⟨he,hv'⟩|⟨he,hu',hv'⟩
  · have hx : 0 < loads p q u v i :=
      add_pos_of_nonneg_of_pos (mul_nonneg hm.left (Int.cast_nonneg (hu.2.2.1 i)))
        (mul_pos hm.right (Int.cast_pos.mpr hv'))
    exact iff_of_true hx (cut_before hs hf hb he)
  · have hnot := (cut_after hs hv hf hb he).not_gt
    simp [loads,joint,hu',hv',hnot]

lemma falling {i : Fin n} (hpk : 0 < R.peak.2) (hle : 0 < R.leave.2)
    (hlt : cut R.peak < cut R.leave) (hm : Mix u v K p q)
    (hua : u.a = R.peak.2) (hub : u.b = R.peak.1)
    (hva : v.a = R.leave.2) (hvb : v.b = R.leave.1)
    (hu : u.v i = u.b) (hv : v.v i = 0) :
    loads p q u v i = (cut R.leave-K)*cut R.peak/(cut R.leave-cut R.peak) := by
  have heu : (u.a:ℝ)*cut R.peak = u.b := by
    rw [hua,hub,cut,mul_div_cancel₀ _ (Int.cast_pos.mpr hpk).ne']
  have hev : (v.a:ℝ)*cut R.leave = v.b := by
    rw [hva,hvb,cut,mul_div_cancel₀ _ (Int.cast_pos.mpr hle).ne']
  have hm' : p*u.a*cut R.peak + q*v.a*cut R.leave = K := by
    rw [mul_assoc,mul_assoc q,heu,hev,hm.mass]
  have ht : cut R.leave-K = p*u.a*(cut R.leave-cut R.peak) := by
    linarith only [hm',congrArg (fun t : ℝ => t*cut R.leave) hm.unit]
  apply (eq_div_iff (sub_pos.mpr hlt).ne').mpr
  rw [ht,loads,joint,hu,hv,← heu,Int.cast_zero]
  ring

def GoodCoord (R : Rule n) (K : ℝ) (x : Vec (Fin n)) (i : Fin n) : Prop :=
  (0 < x i ↔ Active R K i) ∧
  (i.val = 0 →
    (K ≤ cut R.peak → x i = K) ∧
    (cut R.peak < K → K ≤ cut R.leave →
      x i = (cut R.leave-K)*cut R.peak/(cut R.leave-cut R.peak)))

lemma coordinates (hp0 : 0 < R.peak.1) (hpk : 0 < R.peak.2)
    (hle : 0 < R.leave.2) (hlt : cut R.peak < cut R.leave)
    (hen : ∀ i : Fin n, i.val = 0 → R.leave.1*(R.enter i).2 < (R.enter i).1*R.leave.2)
    (hu : Valid P u) (hv : Valid P v) (hf : Faces P u v)
    (hb : Between u v K) (hm : Mix u v K p q) (hg : Sign R u v)
    (hk : 0 < K) (i : Fin n) : GoodCoord R K (loads p q u v) i := by
  have he := (hg i).1
  by_cases hi : i.val = 0
  · have hentry : cut R.leave < cut (R.enter i) := by
      apply (div_lt_div_iff₀ (Int.cast_pos.mpr hle) (Int.cast_pos.mpr he)).mpr
      exact_mod_cast hen i hi
    rcases (hg i).2.2 hi with ⟨ha,hb',hx,hy⟩|⟨ha,hb',ha',hb'',hx,hy⟩|⟨ha,hs⟩
    · have hbefore : K ≤ cut R.peak := by
        apply (le_div_iff₀ (Int.cast_pos.mpr hpk)).mpr
        rw [← ha,← hb',mul_comm]
        exact hb.2
      have heq : loads p q u v i = K := by rw [loads,joint,hx,hy,hm.mass]
      exact ⟨iff_of_true (heq ▸ hk) (.inl ⟨hi,hbefore.trans_lt hlt⟩),
        fun _ => ⟨fun _ => heq,fun hh => (hbefore.not_gt hh).elim⟩⟩
    · have hafter : cut R.peak < K := by
        apply (div_lt_iff₀ (Int.cast_pos.mpr hpk)).mpr
        rw [← ha,← hb',mul_comm]
        exact hb.1
      have hbefore : K ≤ cut R.leave := by
        apply (le_div_iff₀ (Int.cast_pos.mpr hle)).mpr
        rw [← ha',← hb'',mul_comm]
        exact hb.2
      have heq := falling hpk hle hlt hm ha hb' ha' hb'' hx hy
      refine ⟨?_,fun _ => ⟨fun hh => (hafter.not_ge hh).elim,fun _ _ => heq⟩⟩
      have hpos : 0 < cut R.peak := div_pos (Int.cast_pos.mpr hp0) (Int.cast_pos.mpr hpk)
      have hn := (hbefore.trans hentry.le).not_gt
      simp only [heq,Active,hi,hn,true_and,or_false]
      rw [div_pos_iff_of_pos_right (sub_pos.mpr hlt),mul_pos_iff_of_pos_right hpos,sub_pos]
    · have hafter := cut_before hle hf hb ha
      have hlate := hlt.trans hafter
      refine ⟨?_,fun _ => ⟨fun hh => (hlate.not_ge hh).elim,
        fun _ hh => (hafter.not_ge hh).elim⟩⟩
      simp only [Active,hi,hafter.not_gt,and_false,false_or]
      exact start_iff he hu hv hf hb hm hs
  · refine ⟨?_,fun hh => (hi hh).elim⟩
    simp only [Active,hi,false_and,false_or]
    exact start_iff he hu hv hf hb hm ((hg i).2.1 hi)

lemma certified_load [NeZero n] {w : Fin 9 → Point n}
    (h : Correct A d P) (hc : Certified P R w) (hk : 0 < K) :
    ∃ x, Mass x K ∧ supportTest x (adjusted P.meanTable d K x) ∧ Follows R K x := by
  obtain ⟨j,hb⟩ := locate hc hk
  obtain ⟨hp0,hpk,hle,hlt,hen,_,_,_,hv,hf⟩ := hc
  have hlt' : cut R.peak < cut R.leave := by
    apply (div_lt_div_iff₀ (Int.cast_pos.mpr hpk) (Int.cast_pos.mpr hle)).mpr
    exact_mod_cast hlt
  obtain ⟨p,q,hm⟩ := mix_exists (hf j).1 hb
  have hfo := coordinates hp0 hpk hle hlt' hen (hv j.castSucc) (hv j.succ)
    (hf j).1 hb hm (hf j).2 hk
  exact ⟨_,mix_mass (hv j.castSucc) (hv j.succ) hm,
    mix_optimal h (hv j.castSucc) (hv j.succ) (hf j).1 hm,
    fun i => (hfo i).1,fun i => (hfo i).2⟩

lemma from_certificate [NeZero n] {w : Fin 9 → Point n}
    (hc : Network (Data.conductance A)) (h : Correct A 0 P)
    (hw : Certified P R w) : Tracks (Data.conductance A) R := by
  refine ⟨hc,?_⟩
  intro β K hb hk
  have ht := Data.grounded h
  have he := unique_minimum hc ht hb hk
  refine ⟨he,?_⟩
  intro x hx
  obtain ⟨y,hy,hs,hf⟩ := certified_load h hw hk
  have hh : Minimizes (Data.conductance A) β K y := by
    apply (exact_support hc ht hb hk hy).mpr
    intro i j hi
    simpa only [adjusted,Int.cast_zero,mul_zero,zero_mul,add_zero] using hs i j hi
  rw [he.unique hx hh]
  exact hf

/- Specialization to the two networks. -/

lemma six_network : Network six := by
  have hn : ∀ i j, 0 ≤ sixEdge i j := by decide
  have hsym : ∀ i j, sixEdge i j = sixEdge j i := by decide
  have hp : ∀ i : Fin 5, 0 < sixEdge i.castSucc i.succ := by decide
  refine ⟨fun i j => Int.cast_nonneg (hn i j),
    fun i j => by simp only [six,hsym i j],?_⟩
  intro s hs ht
  by_contra! hbad
  have stay (i j : Fin 6) (hi : i ∈ s) (he : 0 < sixEdge i j) : j ∈ s := by
    by_contra h
    exact (Int.cast_pos.mpr he).not_ge (hbad i hi j h)
  have chain (i : Fin 6) : i ∈ s ↔ 0 ∈ s := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      exact Iff.trans ⟨fun h => stay _ _ h (by rw [hsym]; exact hp i),
        fun h => stay _ _ h (hp i)⟩ ih
  obtain ⟨x,hx⟩ := hs
  exact ht (eq_univ_of_forall fun i => (chain i).mpr ((chain x).mp hx))

lemma broom_tree : broom.IsTree :=
  TreeBroom.model_tree (z := (0 : Fin 12)) rfl

lemma broom_leaf : LeafEdge broom 0 1 := by
  have he : ∀ i, broom.Adj 0 i → i = 1 := by decide
  exact ⟨degree_eq_one_iff_existsUnique_adj.mpr ⟨1,by decide,he⟩,by decide⟩

lemma unit_rate : Data.conductance treeEdge = rates broom := by
  funext i j
  unfold Data.conductance treeEdge rates
  split <;> norm_num

lemma six_tracks : Tracks six sixRule :=
  from_certificate (A := sixEdge) six_network sixTables sixChecks

lemma broom_tracks : Tracks (rates broom) unitRule := by
  rw [← unit_rate]
  exact from_certificate (unit_rate ▸ network broom_tree.connected) unitTables unitChecks

lemma gap : Hole := by
  intro β hb x hx
  have hs := ((six_tracks.2 β (9/2) hb (by norm_num)).2 x hx).1
  have h3 : ¬ 0 < x 3 := by rw [hs]; norm_num [Active,cut,sixRule]
  have h5 : ¬ 0 < x 5 := by rw [hs]; norm_num [Active,cut,sixRule]
  exact ⟨(hs 0).mpr (by norm_num [Active,cut,sixRule]),
    (hs 1).mpr (by norm_num [Active,cut,sixRule]),
    (hs 2).mpr (by norm_num [Active,cut,sixRule]),
    le_antisymm (le_of_not_gt h3) (hx.1.1 3),
    (hs 4).mpr (by norm_num [Active,cut,sixRule]),
    le_antisymm (le_of_not_gt h5) (hx.1.1 5)⟩

lemma offset : Shifted := by
  intro T ht K hk
  have he := Data.grounded plusTables
  rw [unit_rate] at he
  rw [response_unique broom_tracks.1 ht he]
  simpa only [Int.cast_ofNat] using certified_load plusTables plusChecks hk

theorem solution : PoreReturnTarget :=
  ⟨broom_tree,broom_leaf,broom_tracks,six_tracks,gap,offset⟩

end
end PoreReturn
