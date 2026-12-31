module

public import PorePath.Target
import Mathlib.Tactic

@[expose] public section

namespace PorePath

noncomputable section
open PoreCriterion Finset

variable {n s a i j : ℕ} {K A : ℝ}

/- I. The unit path and its flux coordinates. -/

lemma connected (n : ℕ) : Network (path n) := by
  refine ⟨by intro i j; unfold path; split <;> norm_num, ?_, ?_⟩
  · intro i j
    simp [path, or_comm]
  · intro t ht hn
    by_contra! bad
    have prop (i j : Fin n) (e : i.val+1=j.val ∨ j.val+1=i.val) (hi : i ∈ t) : j ∈ t := by
      by_contra hj
      have h := bad i hi j hj
      norm_num [path,e] at h
    obtain ⟨i, hi⟩ := ht
    have hn0 : 0 < n := Nat.zero_lt_of_lt i.isLt
    have iff0 (m : ℕ) (hm : m < n) : (⟨m,hm⟩ : Fin n) ∈ t ↔ (⟨0,hn0⟩ : Fin n) ∈ t := by
      induction m with
      | zero => rfl
      | succ k ih =>
        rw [← ih (by omega)]
        exact ⟨prop _ _ (.inr rfl), prop _ _ (.inl rfl)⟩
    exact hn (eq_univ_of_forall fun j => (iff0 j j.isLt).mpr ((iff0 i i.isLt).mp hi))

def dd (n : ℕ) (f : Seq) (i : ℕ) : ℝ :=
  if 0 < i ∧ i < n then f (i-1)-f i else 0

def op (n : ℕ) (f : Seq) : Seq := fun i => dd n f (i+1) - dd n f i

def rev (n : ℕ) (f : Seq) : Seq := fun i => f (n-1-i)

lemma op_sides (hi : i < n) (f : Seq) :
    op n f i = (if 0 < i then f i - f (i-1) else 0) +
      (if i+1 < n then f i - f (i+1) else 0) := by
  simp only [op, dd, Nat.add_one_sub_one, Nat.zero_lt_succ, true_and, hi, and_true]
  split_ifs <;> ring

lemma op_rev (hi : i < n) (f : Seq) :
    op n (rev n f) i = op n f (n-1-i) := by
  rw [op_sides hi, op_sides (by omega : n-1-i < n)]
  unfold rev
  split_ifs <;> try omega
  all_goals
    try rw [show n-1-(i-1) = n-1-i+1 by omega]
    try rw [show n-1-(i+1) = n-1-i-1 by omega]
    ring

lemma op_add (n : ℕ) (f g : Seq) (i : ℕ) :
    op n (fun k => f k + g k) i = op n f i + op n g i := by
  unfold op dd
  split_ifs <;> ring

lemma op_sub (n : ℕ) (f g : Seq) (i : ℕ) :
    op n (fun k => f k - g k) i = op n f i - op n g i := by
  unfold op dd
  split_ifs <;> ring

lemma op_mul (n : ℕ) (c : ℝ) (f : Seq) (i : ℕ) :
    op n (fun k => c * f k) i = c * op n f i := by
  unfold op dd
  split_ifs <;> ring

lemma op_congr {f g : Seq} (hi : i < n) (h : ∀ k < n, f k = g k) :
    op n f i = op n g i := by
  rw [op_sides hi,op_sides hi,h i hi,h (i-1) (by omega)]
  split_ifs <;> try rfl
  all_goals rw [h (i+1) (by omega)]

lemma lap_view (n : ℕ) (f : Seq) : lap (path n) (view n f) = view n (op n f) := by
  funext i
  change (∑ j : Fin n, path n i j * (f i.val - f j.val)) = op n f i.val
  have he (j : Fin n) : path n i j * (f i.val - f j.val) =
      (if j.val = i.val-1 ∧ (0 < i.val) then f i.val-f j.val else 0) +
      (if j.val = i.val+1 then f i.val-f j.val else 0) := by
    unfold path
    split_ifs <;> first | omega | ring
  simp_rw [he, sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j = i.val-1 ∧ (0 < i.val) then f i.val-f j else 0),
    Fin.sum_univ_eq_sum_range (fun j => if j = i.val+1 then f i.val-f j else 0)]
  rw [op_sides i.isLt]
  by_cases h : 0 < i.val
  · simp [h,sum_ite_eq', mem_range, show i.val-1 < n by omega]
  · simp [h,sum_ite_eq', mem_range]

/- II. Empty-chain solution and elimination of the fourth-degree score. -/
def hit (n j : ℕ) : Seq := fun i =>
  if i≤j then ((j:ℝ)-i)*(j+i+1:ℝ)/2
  else ((i:ℝ)-j)*(2*(n:ℝ)-1-i-j)/2

def hits (n : ℕ) : Weights (Fin n) := fun j => view n (hit n j.val)

lemma hit_flux (hj : j < n) (hi : i ≤ n) :
    dd n (hit n j) i = if i≤j then (i:ℝ) else (i:ℝ)-n := by
  by_cases h : i = 0
  · simp [dd,h]
  by_cases h' : i = n
  · simp [dd,h',Nat.not_le.mpr hj]
  have hp : 1 ≤ i := by omega
  simp only [dd, ite_eq_left (show 0 < i ∧ i < n by omega), hit, Nat.cast_sub hp, Nat.cast_one]
  split_ifs <;> try omega
  all_goals
    try rw [show i = j+1 by omega, Nat.cast_add, Nat.cast_one]
    ring

lemma hits_response (n : ℕ) : Response (path n) (fun _ => 1) (hits n) := by
  intro j
  constructor
  · intro i hi
    rw [mem_singleton] at hi
    subst i
    simp [hits,view,hit]
  · intro i hi
    have hne : i.val ≠ j.val := fun e => hi (mem_singleton.mpr (Fin.ext e))
    unfold hits
    rw [lap_view]
    change op n (hit n j.val) i.val = 1
    rw [op,hit_flux j.isLt i.isLt,hit_flux j.isLt i.isLt.le,Nat.cast_succ]
    split_ifs <;> first | omega | ring

def rbase (n : ℕ) : ℝ := ((n:ℝ)-1)*(2*(n:ℝ)-1)/6

def read0 (n : ℕ) : Seq := fun j => (j:ℝ)^2+(1-(n:ℝ))*j+rbase n

/-- Primitive of a quadratic on the nonnegative integers. -/
def quad (a b c x : ℝ) : ℝ := a*x*(x-1)*(2*x-1)/6 + b*x*(x-1)/2 + c*x

lemma sum_quad (a b c : ℝ) (n : ℕ) :
    (∑ j : Fin n, (a*(j.val:ℝ)^2+b*j.val+c)) = quad a b c n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => a*(j:ℝ)^2+b*j+c)]
  induction n with
  | zero => simp [quad]
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    unfold quad
    ring

lemma first_read (hn : 0 < n) :
    readAt (hits n) ⟨0,hn⟩ = rbase n := by
  have hv (i : Fin n) : hits n ⟨0,hn⟩ i =
      (-1/2:ℝ)*(i.val:ℝ)^2+((n:ℝ)-1/2)*i.val+0 := by
    simp only [hits,view,hit,Nat.cast_zero]
    split
    · rw [show i.val=0 by omega]
      norm_num
    · ring
  unfold readAt
  simp_rw [hv]
  rw [sum_quad,Fintype.card_fin,div_eq_iff (by positivity : (n:ℝ)≠0)]
  unfold quad rbase
  ring

lemma read_formula (j : Fin n) : readAt (hits n) j = read0 n j.val := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  let : Nonempty (Fin n) := ⟨j⟩
  have h := green_symm (connected n) (hits_response n) j ⟨0,hn⟩
  unfold green at h
  rw [first_read hn,Fintype.card_fin] at h
  replace h := (div_left_inj₀ (by positivity : (n:ℝ)≠0)).mp h
  simp only [hits, view, hit, Nat.zero_le, ↓reduceIte, Nat.cast_zero] at h
  unfold read0
  split at h
  · have he : j.val = 0 := by omega
    rw [he] at h
    rw [he]
    push_cast at *
    linarith
  · linarith

lemma path_scale (n : ℕ) : scale (hits n) = n * alpha n := by
  unfold scale
  simp_rw [read_formula]
  have e (j : Fin n) : read0 n j.val =
      1*(j.val:ℝ)^2+(1-(n:ℝ))*j.val+rbase n := by simp [read0]
  simp_rw [e]
  rw [sum_quad]
  unfold quad rbase alpha
  ring

def term (n i j : ℕ) : ℝ := hit n j i * (hit n j i + read0 n j)
def total (n : ℕ) : Seq := fun i => ∑ j ∈ range n, term n i j

lemma score_total (n : ℕ) : score (hits n) = view n (total n) := by
  funext i
  unfold score
  simp_rw [read_formula]
  exact Fin.sum_univ_eq_sum_range (term n i.val) n

def primitive (n i j : ℕ) : ℝ :=
  let N : ℝ := n
  let I : ℝ := i
  let lo := fun z => (I-N) * quad 2 (2-3*N) (-I^2+2*I*N+N^2/3-3*N/2+1/6) z
  let hi := fun z => I * quad 2 (2-N) (-I^2+N^2/3-N/2+1/6) z
  if j ≤ i then lo j else lo I + hi j - hi I

lemma step_primitive (hi : 0 < i) (hin : i < n) (hj : j < n) :
    term n (i-1) j - term n i j = primitive n i (j+1)-primitive n i j := by
  have h := hit_flux hj hin.le
  rw [dd, ite_eq_left ⟨hi,hin⟩] at h
  have he := eq_add_of_sub_eq h
  unfold term
  rw [he]
  simp only [hit, read0, rbase, primitive, quad, Nat.cast_add, Nat.cast_one]
  split_ifs <;> try omega
  all_goals
    try rw [show j = i by omega]
    ring

def polynomial (n : ℕ) : Seq := fun i =>
  (n:ℝ)*i*(n-i:ℝ)*(n-2*i:ℝ)/6

lemma total_flux (hi : i ≤ n) : dd n (total n) i = polynomial n i := by
  by_cases h : i = 0
  · simp [h,dd,polynomial]
  by_cases e : i = n
  · simp [e,dd,polynomial]
  have h0 : 0 < i := by omega
  have h1 : i < n := by omega
  rw [dd,ite_eq_left ⟨h0,h1⟩,total,total, ← sum_sub_distrib]
  refine (sum_congr rfl (fun j hj => step_primitive h0 h1 (mem_range.mp hj))).trans ?_
  rw [sum_range_sub]
  simp only [primitive,Nat.zero_le,↓reduceIte,Nat.not_le.mpr h1, Nat.cast_zero, quad,
    polynomial]
  ring

def firstLap (n : ℕ) : Seq := fun i => polynomial n (i+1) - polynomial n i

lemma score_first (n : ℕ) :
    lap (path n) (score (hits n)) = view n (firstLap n) := by
  rw [score_total, lap_view]
  funext i
  change dd n (total n) (i.val+1) - dd n (total n) i.val = _
  rw [total_flux i.isLt,total_flux i.isLt.le]
  rfl

lemma score_second (hn : 3 ≤ n) (i : Fin n) :
    lap (path n) (lap (path n) (score (hits n))) i =
      (n:ℝ)^2 * ends n i.val - 2*n := by
  rw [score_first,lap_view]
  change op n (firstLap n) i.val = _
  rw [op_sides i.isLt]
  simp only [firstLap, polynomial, ends, spike]
  split_ifs <;> try omega
  all_goals
    push_cast
    try rw [Nat.cast_sub (show 1 ≤ i.val by omega), Nat.cast_one]
    try rw [show (i.val:ℝ) = 0 by exact_mod_cast (show i.val=0 by omega)]
    try rw [show (n:ℝ) = i.val+1 by exact_mod_cast (show n=i.val+1 by omega)]
    ring

/- III. The screened response on a central interval. -/

lemma inner (hn : n = a+s+a) (hi : i < s) (f g : Seq)
    (h : ∀ j < s, g (a+j) = f j) :
    op n g (a+i) = op s f i +
      (if 0 < a then (f 0-g (a-1))*spike 0 i + (f (s-1)-g (a+s))*spike (s-1) i
       else 0) := by
  rw [op_sides (by omega : a+i < n), op_sides hi, h i hi]
  by_cases h0 : i = 0
  · subst i
    simp only [Nat.add_zero, Nat.lt_irrefl, ↓reduceIte, spike]
    by_cases he : s = 1
    · subst s
      simp only [Nat.sub_self, ↓reduceIte,Nat.lt_irrefl]
      split_ifs <;> first | omega | ring
    · rw [h 1 (by omega)]
      split_ifs <;> first | omega | ring
  · rw [show a+i-1 = a+(i-1) by omega, h (i-1) (by omega)]
    unfold spike
    by_cases he : i+1 = s
    · rw [Nat.add_assoc a i 1, he, show s-1 = i by omega]
      split_ifs <;> first | omega | ring
    · rw [Nat.add_assoc a i 1, h (i+1) (by omega)]
      split_ifs <;> first | omega | ring

structure Screen (A : ℝ) (s : ℕ) (f : Seq) : Prop where
  left : 0 < f 0
  bound : f 0 ≤ 2
  symm : ∀ i < s, f i = f (s-1-i)
  pos : ∀ i < s, 0 < f i
  max : ∀ i < s, f i ≤ f 0
  strict : ∀ i, 0 < i → i+1 < s → f i < f 0
  solve : ∀ i < s, f i + A * op s f i = ends s i

lemma Screen.right {f : Seq} (hf : Screen A s f) (hs : 0 < s) : f (s-1) = f 0 := by
  simpa using (hf.symm 0 hs).symm

lemma shrink_facts (hA : 0 < A) {S : ℝ} (hS : 0 < S) :
    0 < shrink A S ∧ shrink A S < 1 ∧
      A*(shrink A S*S-(1-shrink A S)) = -shrink A S ∧
      shrink A S*S < 1-shrink A S := by
  have hd : 0 < A+1+A*S := by positivity
  have hr : 0 < shrink A S := by unfold shrink; positivity
  have e : A*(shrink A S*S-(1-shrink A S)) = -shrink A S := by
    unfold shrink
    field_simp
    ring
  refine ⟨hr, (div_lt_iff₀ hd).mpr (by nlinarith),e, ?_⟩
  exact sub_neg.mp (neg_of_mul_neg_right (e.trans_lt (neg_neg_of_pos hr)) hA.le)

lemma profile_step (hs : 0 < s) :
    profile A (s+2) 0 = 1 - shrink A (profile A s 0) ∧
    profile A (s+2) (s+1) = 1 - shrink A (profile A s 0) ∧
    ∀ i < s, profile A (s+2) (1+i) = shrink A (profile A s 0)*profile A s i := by
  cases s with
  | zero => omega
  | succ k =>
    rw [show k.succ+2 = k+3 by rfl,profile]
    refine ⟨by simp, by simp, ?_⟩
    intro i hi
    dsimp only
    rw [ite_eq_right (by omega), show 1+i-1=i by omega]

lemma screen_step (hA : 0 < A) (hs : 0 < s) (h : Screen A s (profile A s)) :
    Screen A (s+2) (profile A (s+2)) := by
  let f := profile A s
  let g := profile A (s+2)
  let r := shrink A (f 0)
  have hl : g 0 = 1-r := (profile_step hs).1
  have hr : g (s+1) = 1-r := (profile_step hs).2.1
  have hm : ∀ i < s, g (1+i) = r*f i := (profile_step hs).2.2
  obtain ⟨hp,hu,he,hlt⟩ := shrink_facts hA h.left
  change 0 < r at hp
  change r < 1 at hu
  change A*(r*f 0-(1-r)) = -r at he
  change r*f 0 < 1-r at hlt
  have hright : f (s-1) = f 0 := h.right hs
  have strict (i : ℕ) (hi : 0 < i) (hj : i+1 < s+2) : g i < g 0 := by
    rw [show i = 1+(i-1) by omega, hm _ (by omega), hl]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h.max _ (by omega)) hp.le) hlt
  change Screen A (s+2) g
  refine ⟨by rw [hl]; linarith, by rw [hl]; linarith, ?_, ?_, ?_,strict, ?_⟩
  · intro i hi
    by_cases h0 : i = 0
    · rw [h0, show s+2-1-0 = s+1 by omega, hl, hr]
    by_cases hend : i = s+1
    · rw [hend, show s+2-1-(s+1) = 0 by omega, hl, hr]
    have eq1 := hm (i-1) (by omega)
    rw [show 1+(i-1)=i by omega] at eq1
    have eq2 := hm (s-1-(i-1)) (by omega)
    rw [show 1+(s-1-(i-1))=s+2-1-i by omega] at eq2
    rw [eq1,eq2]
    exact congrArg (r * ·) (h.symm _ (by omega))
  · intro i hi
    by_cases h0 : i = 0
    · rw [h0,hl]; linarith
    by_cases hend : i = s+1
    · rw [hend,hr]; linarith
    rw [show i = 1+(i-1) by omega, hm _ (by omega)]
    exact mul_pos hp (h.pos _ (by omega))
  · intro i hi
    by_cases h0 : i = 0
    · rw [h0]
    by_cases hend : i = s+1
    · rw [hend,hr,hl]
    exact (strict i (by omega) (by omega)).le
  · intro i hi
    by_cases h0 : i = 0
    · subst i
      have h1 : g 1 = r*f 0 := hm 0 hs
      rw [op_sides hi,hl,h1]
      simp [ends,spike]
      linarith
    by_cases hend : i = s+1
    · subst i
      have h1 := hm (s-1) (by omega)
      rw [show 1+(s-1) = s by omega, hright] at h1
      rw [op_sides hi, hr, show s+1-1=s by omega,h1]
      simp [ends,spike]
      linarith
    obtain ⟨j,hj,rfl⟩ : ∃ j < s, i = 1+j := ⟨i-1,by omega,by omega⟩
    rw [inner (by omega : s+2 = 1+s+1) hj (fun k => r*f k) g hm, hm j hj,
      op_mul, ite_eq_left (by decide : 0 < 1), Nat.sub_self, hl,
      show 1+s=s+1 by omega, hr, hright]
    rw [show ends (s+2) (1+j)=0 by unfold ends spike; split_ifs <;> first | omega | ring]
    have hh : f j + A*op s f j = spike 0 j + spike (s-1) j := h.solve j hj
    linear_combination r * hh + (spike 0 j + spike (s-1) j) * he

lemma screen (hA : 0 < A) (hs : 0 < s) : Screen A s (profile A s) := by
  cases s with
  | zero => omega
  | succ s =>
    induction s using Nat.twoStepInduction with
    | zero =>
      refine ⟨by norm_num [profile], by norm_num [profile], ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi; simp [profile]
      · intro i hi; norm_num [profile]
      · intro i hi; simp [profile]
      · intro i hi hj; omega
      · intro i hi
        rw [show i=0 by omega]
        norm_num [profile,op,dd,ends,spike]
    | one =>
      refine ⟨by norm_num [profile], by norm_num [profile], ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi; simp [profile]
      · intro i hi; norm_num [profile]
      · intro i hi; simp [profile]
      · intro i hi hj; omega
      · intro i hi
        interval_cases i <;> norm_num [profile,op,dd,ends,spike]
    | more s ih _ => exact screen_step hA (Nat.succ_pos _) (ih (Nat.succ_pos _))

lemma alpha_pos (hn : 3 ≤ n) : 0 < alpha n := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  unfold alpha
  nlinarith

lemma step_bounds (hA : 0 < A) {d S : ℝ}
    (hd : 0 < d) (hS : 0 < S) (hl : 2 ≤ d*S) (hu : d*S < 4)
    (ha : d*(d-2) < 8*A) :
    2 < (d+2)*(1-shrink A S) ∧ (d+2)*(1-shrink A S) < 4 := by
  have hden : 0 < A+1+A*S := by positivity
  rw [show 1-shrink A S = (1+A*S)/(A+1+A*S) by unfold shrink; field_simp; ring,
    ← mul_div_assoc]
  constructor
  · rw [lt_div_iff₀ hden]
    nlinarith only [hd,mul_le_mul_of_nonneg_left hl hA.le]
  · rw [div_lt_iff₀ hden]
    by_cases h : 2 ≤ d
    · apply lt_of_mul_lt_mul_left _ hd.le
      linarith only [ha,mul_nonneg (mul_nonneg hA.le (sub_nonneg.mpr h)) (sub_nonneg.mpr hu.le)]
    · nlinarith only [hA, mul_pos (sub_pos.mpr (lt_of_not_ge h)) (show 0 < 1+A*S by positivity)]

lemma every_bound (hn : 3 ≤ n) (hs : 0 < s) (ht : s ≤ n) :
    2 ≤ (s:ℝ)*profile (alpha n) s 0 ∧ (s:ℝ)*profile (alpha n) s 0 < 4 ∧
      (3 ≤ s → 2 < (s:ℝ)*profile (alpha n) s 0) := by
  cases s with
  | zero => omega
  | succ s =>
    induction s using Nat.twoStepInduction with
    | zero => norm_num [profile]
    | one => norm_num [profile]
    | more k ih _ =>
      have ih' := ih (by omega) (by omega)
      have h := alpha_pos hn
      have ht' : (k:ℝ)+3 ≤ n := by exact_mod_cast (show k+3 ≤ n by omega)
      have hb : (k.succ:ℝ)*((k.succ:ℝ)-2) < 8*alpha n := by
        unfold alpha
        push_cast
        nlinarith [sq_le_sq₀ (by positivity : 0 ≤ (k:ℝ)+3) (Nat.cast_nonneg (α := ℝ) n) |>.mpr ht']
      have r := step_bounds h (by positivity : 0 < (k.succ:ℝ))
        (screen h (Nat.succ_pos k)).left ih'.1 ih'.2.1 hb
      change 2 ≤ ((k.succ+2:ℕ):ℝ)*profile (alpha n) (k.succ+2) 0 ∧
        ((k.succ+2:ℕ):ℝ)*profile (alpha n) (k.succ+2) 0 < 4 ∧
        (3 ≤ k.succ+2 → 2 < ((k.succ+2:ℕ):ℝ)*profile (alpha n) (k.succ+2) 0)
      rw [(profile_step (Nat.succ_pos k)).1,Nat.cast_add,Nat.cast_ofNat]
      exact ⟨r.1.le,r.2,fun _ => r.1⟩

lemma end_bounds (hn : 3 ≤ n) :
    2 < n*tip n 0 ∧ n*tip n 0 < 4 ∧ 0 < critical n := by
  have h := every_bound hn (show 0 < n by omega) le_rfl
  have hl : 2 < n*tip n 0 := h.2.2 hn
  have hu : n*tip n 0 < 4 := h.2.1
  exact ⟨hl,hu,div_pos (mul_pos (by positivity) (sub_pos.mpr hl)) (sub_pos.mpr hu)⟩

/- IV. Selection of the free boundary. -/

lemma base_pos (n : ℕ) (hK : 0 < K) : 0 < base n K := by
  unfold base
  positivity

lemma budget (hn : 3 ≤ n) (K : ℝ) :
    (n:ℝ)*base n K = K + 2*force n K := by
  have hn0 : 0 < (n:ℝ) := by positivity
  unfold base force
  field_simp
  ring

lemma budget_core (hn : 3 ≤ n) (ha : 2*a < n) (K : ℝ) :
    ((n-2*a:ℕ):ℝ) * base n K = K + 2*gap n K a := by
  rw [Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat]
  unfold gap
  linarith only [budget hn K]

lemma tip_screen (hn : 3 ≤ n) (ha : 2*a < n) :
    Screen (alpha n) (n-2*a) (profile (alpha n) (n-2*a)) :=
  screen (alpha_pos hn) (by omega)

lemma denom (hn : 3 ≤ n) (ha : 2*a < n) : 0 < 1-ratio a*(1-tip n a) := by
  have h : 0 < tip n a := (tip_screen hn ha).left
  have hr : 0 ≤ ratio a := by unfold ratio; positivity
  have hl : ratio a < 1 := (div_lt_iff₀ (by positivity : (0:ℝ) < a+1)).mpr (by linarith)
  nlinarith

lemma rim_eq (hn : 3 ≤ n) (ha : 2*a < n) (K : ℝ) :
    rim n K a = base n K - gap n K a * tip n a - (1-tip n a)*loss n K a := by
  have e := div_mul_cancel₀ (base n K - gap n K a * tip n a -
    (1-tip n a)*cost n K a/alpha n) (denom hn ha).ne'
  unfold rim loss
  unfold rim
  linarith only [e,show (1-tip n a)*(cost n K a/alpha n) =
    (1-tip n a)*cost n K a/alpha n by ring]

lemma loss_eq (hn : 3 ≤ n) (a : ℕ) (K : ℝ) :
    alpha n*((a:ℝ)+1)*loss n K a + alpha n*a*rim n K a = ((a:ℝ)+1)*cost n K a := by
  have h := alpha_pos hn
  unfold loss ratio
  field_simp
  ring

lemma room (ha : 2*a < n) : 4*(a:ℝ)*(a+1:ℝ) ≤ 6*alpha n := by
  have e : 2*(a:ℝ)+1 ≤ n := by exact_mod_cast (show 2*a+1 ≤ n by omega)
  unfold alpha
  nlinarith [sq_le_sq₀ (by positivity : 0 ≤ 2*(a:ℝ)+1) (Nat.cast_nonneg (α := ℝ) n) |>.mpr e]

lemma innermost (hn : 3 ≤ n) (hK : 0 < K) (ha : 2*a < n) (he : n ≤ 2*a+2) :
    0 ≤ rim n K a := by
  have h := budget_core hn ha K
  have hA := alpha_pos hn
  have hb := base_pos n hK
  apply div_nonneg _ (denom hn ha).le
  rcases (show n-2*a = 1 ∨ n-2*a = 2 by omega) with h1 | h2
  · rw [h1,Nat.cast_one,one_mul] at h
    rw [show tip n a = 2 by simp [tip,h1,profile]]
    have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have u : 0 ≤ alpha n - (a:ℝ)/4 := by nlinarith [room ha]
    have v : 0 ≤ (a:ℝ)*(a-1:ℝ)*base n K := by
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) hb.le
    rw [sub_nonneg, div_le_iff₀ hA]
    unfold cost
    linarith only [mul_nonneg hK.le u, v, mul_pos (show 0 < (a:ℝ) by positivity) hb,
      congrArg (fun x : ℝ => alpha n*x) h, congrArg (fun x : ℝ => (a:ℝ)*x) h]
  · rw [h2,Nat.cast_ofNat] at h
    rw [show tip n a = 1 by simp [tip,h2,profile]]
    simp only [sub_self,zero_mul,zero_div,sub_zero,mul_one]
    linarith

lemma choose_interval (hn : 3 ≤ n) (hK : 0 < K) : ∃! a, First n K a := by
  classical
  have h : ∃ a, 2*a < n ∧ 0 ≤ rim n K a :=
    ⟨(n-1)/2,by omega,innermost hn hK (by omega) (by omega)⟩
  let a := Nat.find h
  have ha : 2*a < n ∧ 0 ≤ rim n K a := Nat.find_spec h
  have hf : First n K a := by
    refine ⟨ha.1,ha.2,?_⟩
    intro j hj
    exact lt_of_not_ge fun hg => Nat.find_min h hj ⟨by omega,hg⟩
  refine ⟨a,hf,?_⟩
  intro j hj
  exact le_antisymm (le_of_not_gt fun e => (hj.2.2 a e).not_ge ha.2)
    (Nat.find_min' h ⟨hj.1,hj.2.1⟩)

lemma previous_tip (ha : 2*a < n) (hp : 0 < a) :
    tip n (a-1) = 1-shrink (alpha n) (tip n a) := by
  unfold tip
  rw [show n-2*(a-1) = (n-2*a)+2 by omega]
  exact (profile_step (by omega : 0 < n-2*a)).1

lemma previous_cost (hp : 0 < a) (n : ℕ) (K : ℝ) :
    ((a:ℝ)+1)*cost n K a = (a:ℝ)*(gap n K a+cost n K (a-1)) := by
  unfold cost gap
  rw [Nat.cast_sub hp,Nat.cast_one]
  ring

lemma previous_gap (hp : 0 < a) (n : ℕ) (K : ℝ) :
    gap n K (a-1) = gap n K a+base n K := by
  unfold gap
  rw [Nat.cast_sub hp,Nat.cast_one]
  ring

lemma previous (hn : 3 ≤ n) (hf : First n K a) (hp : 0 < a) :
    alpha n * (base n K - gap n K a*tip n a) < gap n K a + cost n K (a-1) := by
  have h := hf.2.2 (a-1) (by omega)
  have hA := alpha_pos hn
  have ha := hf.1
  have hS : 0 < tip n a := (tip_screen hn ha).left
  rw [rim, div_lt_iff₀ (denom hn (by omega : 2*(a-1) < n)), zero_mul,
    previous_gap hp, previous_tip ha hp] at h
  let D := alpha n + 1 + alpha n*tip n a
  have hd : 0 < D := by unfold D; positivity
  have e : (base n K - (gap n K a+base n K)*(1-shrink (alpha n) (tip n a)) -
      (1-(1-shrink (alpha n) (tip n a)))*cost n K (a-1)/alpha n)*D =
      alpha n * (base n K - gap n K a * tip n a) - (gap n K a+cost n K (a-1)) := by
    unfold shrink
    change (base n K - (gap n K a+base n K)*(1-alpha n/D) -
      (1-(1-alpha n/D))*cost n K (a-1)/alpha n)*D = _
    field_simp
    unfold D
    ring
  exact sub_neg.mp (e.symm.trans_lt (mul_neg_of_neg_of_pos h hd))

lemma loss_pos (hn : 3 ≤ n) (hf : First n K a) (hp : 0 < a) : 0 < loss n K a := by
  have h := previous hn hf hp
  have hA := alpha_pos hn
  have hS : 0 < tip n a := (tip_screen hn hf.1).left
  have he := loss_eq hn a K
  rw [rim_eq hn hf.1,previous_cost hp] at he
  apply pos_of_mul_pos_right _ (show 0 ≤ alpha n * (1+a*tip n a) by positivity)
  linarith only [he,mul_lt_mul_of_pos_left h (show 0 < (a:ℝ) by positivity)]

lemma gap_lower (hn : 3 ≤ n) (hK : 0 < K) (hf : First n K a) :
    base n K / 3 < gap n K a := by
  have hb := base_pos n hK
  have hA := alpha_pos hn
  have ha := hf.1
  by_cases hp : a = 0
  · subst a
    have hl : (3:ℝ) ≤ n := by exact_mod_cast hn
    have e := budget_core hn ha K
    simp only [mul_zero,Nat.sub_zero] at e
    have he : 2 * gap n K 0 = n+K := by unfold gap force; push_cast; ring
    linarith only [hl,hb,e,he,mul_le_mul_of_nonneg_right hl hb.le]
  have hp' : 0 < a := by omega
  have ha' : 0 < (a:ℝ) := by positivity
  have h := mul_lt_mul_of_pos_left (previous hn hf hp') ha'
  rw [← previous_cost hp'] at h
  have hs : 0 < tip n a := (tip_screen hn ha).left
  have hu : tip n a ≤ 2 := (tip_screen hn ha).bound
  by_contra! hx
  have hq : gap n K a * tip n a ≤ 2 * base n K / 3 := by
    linarith only [mul_le_mul_of_nonneg_right hx hs.le, mul_le_mul_of_nonneg_left hu hb.le]
  have ht : cost n K a ≤ (a:ℝ)^2 * base n K / 6 := by
    unfold cost
    linarith only [mul_le_mul_of_nonneg_left hx ha'.le]
  have hv : 2*(a:ℝ)*(a+1:ℝ) ≤ 3*alpha n := by linarith only [room ha]
  linarith only [h, mul_le_mul_of_nonneg_left hq (mul_pos ha' hA).le,
    mul_le_mul_of_nonneg_left ht (show 0 ≤ (a:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right hv (mul_pos ha' hb).le,mul_pos (mul_pos ha' hb) hA]

lemma no_loss (n : ℕ) (K : ℝ) : loss n K 0 = 0 := by simp [loss, cost, ratio]

lemma loss_nn (hn : 3 ≤ n) (hf : First n K a) : 0 ≤ loss n K a := by
  by_cases h : a = 0
  · rw [h,no_loss]
  exact (loss_pos hn hf (by omega)).le

lemma gap_left (hn : 3 ≤ n) (hK : 0 < K) (hf : First n K a) :
    0 < gap n K a - loss n K a := by
  have hl := gap_lower hn hK hf
  have hq : 0 < gap n K a := lt_trans (div_pos (base_pos n hK) (by norm_num)) hl
  have hA := alpha_pos hn
  have e : 0 ≤ (a:ℝ)*(a-1:ℝ) := by
    by_cases h : a = 0
    · simp [h]
    have h1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    exact mul_nonneg (by positivity) (by linarith)
  have hs : cost n K a ≤ (a:ℝ)^2 * gap n K a / 2 := by
    unfold cost
    linarith only [mul_le_mul_of_nonneg_left hl.le e]
  have hr : (a:ℝ)^2 < 2*alpha n := by nlinarith [room hf.1]
  have hu : cost n K a / alpha n < gap n K a := by
    rw [div_lt_iff₀ hA]
    linarith only [hs,mul_lt_mul_of_pos_right hr hq]
  unfold loss
  linarith only [hu, mul_nonneg (by unfold ratio; positivity : 0 ≤ ratio a) hf.2.1]

lemma core_left (hn : 3 ≤ n) (ha : 2*a < n) (K : ℝ) :
    core n K a 0 = rim n K a + loss n K a := by
  change base n K - (gap n K a - loss n K a)*tip n a = _
  linarith only [rim_eq hn ha K]

lemma core_right (hn : 3 ≤ n) (ha : 2*a < n) (K : ℝ) :
    core n K a (n-2*a-1) = core n K a 0 := by
  unfold core
  rw [(tip_screen hn ha).right (by omega)]

lemma core_symm (hn : 3 ≤ n) (ha : 2*a < n) (K : ℝ) (hi : i < n-2*a) :
    core n K a i = core n K a (n-2*a-1-i) := by
  unfold core
  rw [(tip_screen hn ha).symm i hi]

lemma core_strict (hn : 3 ≤ n) (hK : 0 < K) (hf : First n K a)
    (hl : 0 < i) (hr : i+1 < n-2*a) :
    0 < core n K a i := by
  have h0 : 0 ≤ core n K a 0 := by
    rw [core_left hn hf.1]
    exact add_nonneg hf.2.1 (loss_nn hn hf)
  apply lt_of_le_of_lt h0
  unfold core
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left
    ((tip_screen hn hf.1).strict i hl hr) (gap_left hn hK hf)) _

lemma design_inside (ha : 2*a < n) (K : ℝ) (hi : i < n-2*a) :
    design n K a (a+i) = core n K a i - loss n K a * ends (n-2*a) i := by
  rw [design,ite_eq_left (by omega),Nat.add_sub_cancel_left]

lemma design_edge (hn : 3 ≤ n) (ha : 2*a < n) (K : ℝ) :
    design n K a a = if n-2*a = 1 then K else rim n K a := by
  have e := design_inside ha K (by omega : 0 < n-2*a)
  rw [Nat.add_zero,core_left hn ha] at e
  by_cases h : n-2*a = 1
  · have he := budget_core hn ha K
    have hg := rim_eq hn ha K
    rw [show tip n a = 2 by simp [tip,h,profile]] at hg
    rw [h,Nat.cast_one] at he
    rw [ite_eq_left h,e,h]
    norm_num [ends,spike]
    linarith
  · rw [ite_eq_right h,e]
    simp [ends, spike, show 0 ≠ n-2*a-1 by omega]

lemma design_symm (hn : 3 ≤ n) (ha : 2*a < n) (K : ℝ) (hi : i < n) :
    design n K a i = design n K a (n-1-i) := by
  by_cases h : a ≤ i ∧ i < n-a
  · rw [design,design,ite_eq_left h,ite_eq_left (by omega),
      core_symm hn ha K (by omega : i-a < n-2*a),show n-2*a-1-(i-a) = n-1-i-a by omega]
    unfold ends spike
    split_ifs <;> first | omega | ring
  · rw [design,design,ite_eq_right h,ite_eq_right (by omega)]

lemma design_off (hi : i < n) (h : i < a ∨ n-1-i < a) (K : ℝ) : design n K a i = 0 := by
  rw [design,ite_eq_right (by omega)]

lemma design_strict (hn : 3 ≤ n) (hK : 0 < K) (hf : First n K a)
    (hl : a < i) (hr : a < n-1-i) : 0 < design n K a i := by
  rw [design,ite_eq_left (by omega)]
  have h : ends (n-2*a) (i-a) = 0 := by
    unfold ends spike
    split_ifs <;> first | omega | ring
  rw [h,mul_zero,sub_zero]
  exact core_strict hn hK hf (by omega) (by omega)

lemma design_nn (hn : 3 ≤ n) (hK : 0 < K) (hf : First n K a)
    (hi : i < n) : 0 ≤ design n K a i := by
  have h := design_edge hn hf.1 K
  have he : 0 ≤ design n K a a := by rw [h]; split; exacts [hK.le,hf.2.1]
  by_cases ho : i < a ∨ n-1-i < a
  · rw [design_off hi ho]
  by_cases hl : i=a
  · rw [hl]; exact he
  by_cases hr : n-1-i=a
  · rw [design_symm hn hf.1 K hi,hr]; exact he
  exact (design_strict hn hK hf (by omega) (by omega)).le

lemma activation (hn : 3 ≤ n) (hf : First n K a) :
    0 < design n K a 0 ↔ critical n < K := by
  have he : 0 < rim n K 0 ↔ critical n < K := by
    have h := (end_bounds hn).2.1
    rw [critical,div_lt_iff₀ (sub_pos.mpr h),rim_eq hn (by omega), no_loss, mul_zero,
      sub_zero, gap, Nat.cast_zero, zero_mul,sub_zero]
    have hn0 : 0 < (n:ℝ) := by positivity
    have e := budget hn K
    unfold force at *
    rw [← mul_lt_mul_iff_right₀ hn0]
    constructor <;> intro z <;> linarith only [e,z]
  rw [← he]
  by_cases ha : a = 0
  · subst a
    rw [design_edge hn hf.1,ite_eq_right (by omega)]
  · have h := hf.2.2 0 (by omega)
    rw [design_off (by omega : 0 < n) (.inl (by omega : 0 < a))]
    exact iff_of_false (lt_irrefl _) (not_lt.mpr h.le)

/- V. A dual potential. Its slopes are cubic up to the free boundary. -/

def slope (n : ℕ) (K : ℝ) (a : ℕ) : Seq := fun i =>
  (i:ℝ)*(alpha n*loss n K a/a) +
  (i:ℝ)*(a-i:ℝ)*(3*force n K-base n K*(a+i:ℝ))/6

def well (n : ℕ) (K : ℝ) (a : ℕ) : Seq := fun i =>
  ∑ j ∈ range (a+1), if i < j then slope n K a j else 0

def wall (n : ℕ) (K : ℝ) (a : ℕ) : Seq := fun i =>
  if i < a then slope n K a (i+1) - slope n K a i else 0

def lip (a : ℕ) : Seq := fun i => if 0 < a then spike a i - spike (a-1) i else 0

lemma slope_zero (n : ℕ) (K : ℝ) (a : ℕ) : slope n K a 0 = 0 := by simp [slope]

lemma slope_tip (n : ℕ) (K : ℝ) (a : ℕ) :
    slope n K a a = alpha n * loss n K a := by
  by_cases ha : a = 0
  · simp [ha,slope_zero,no_loss]
  simp only [slope,sub_self,mul_zero,zero_mul,zero_div,add_zero]
  field_simp

lemma slope_next (hn : 3 ≤ n) (ha : 0 < a) (K : ℝ) :
    slope n K a (a+1) = -alpha n * rim n K a := by
  have he := loss_eq hn a K
  unfold cost gap at he
  unfold slope
  push_cast
  have h0 : (a:ℝ) ≠ 0 := by positivity
  field_simp
  linarith only [he]

lemma slope_eq (hi : 0 < i) (n : ℕ) (K : ℝ) (a : ℕ) :
    2*slope n K a i - slope n K a (i-1) - slope n K a (i+1) =
    force n K - base n K*i := by
  unfold slope
  rw [Nat.cast_sub hi,Nat.cast_add,Nat.cast_one]
  ring

lemma slope_nn (hn : 3 ≤ n) (hK : 0 < K) (hf : First n K a) (hi : i ≤ a) :
    0 ≤ slope n K a i := by
  have hu := loss_nn hn hf
  have hA := alpha_pos hn
  have hb := base_pos n hK
  have hg := gap_lower hn hK hf
  unfold gap at hg
  have hi' : (i:ℝ) ≤ a := by exact_mod_cast hi
  have hw : 0 ≤ 3*force n K - base n K*(a+i:ℝ) := by
    linarith only [hg,hb,mul_le_mul_of_nonneg_left hi' hb.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hb.le]
  have hs := sub_nonneg.mpr hi'
  unfold slope
  positivity

lemma well_nn (hn : 3 ≤ n) (hK : 0 < K) (hf : First n K a) (i : ℕ) :
    0 ≤ well n K a i := by
  apply sum_nonneg
  intro j hj
  have h := mem_range.mp hj
  split
  · exact slope_nn hn hK hf (by omega)
  · exact le_rfl

lemma well_zero (hi : a ≤ i) (n : ℕ) (K : ℝ) : well n K a i = 0 := by
  apply sum_eq_zero
  intro j hj
  have h := mem_range.mp hj
  exact ite_eq_right (by omega)

lemma well_flux (ha : 2*a < n) (K : ℝ) (i : ℕ) :
    dd n (well n K a) i = if i ≤ a then slope n K a i else 0 := by
  by_cases h0 : i = 0
  · simp [dd,h0,slope_zero]
  by_cases h : i < n
  · rw [dd,ite_eq_left ⟨by omega,h⟩,well,well,← sum_sub_distrib]
    have e (j : ℕ) :
        (if i-1 < j then slope n K a j else 0) - (if i < j then slope n K a j else 0) =
        (if j = i then slope n K a j else 0) := by
      split_ifs <;> first | omega | ring
    simp_rw [e]
    simp [sum_ite_eq',mem_range]
  · rw [dd,ite_eq_right (by omega),ite_eq_right (by omega)]

lemma well_op (ha : 2*a < n) (K : ℝ) (i : ℕ) :
    op n (well n K a) i = wall n K a i - alpha n*loss n K a * spike a i := by
  rw [op,well_flux ha,well_flux ha,wall,spike]
  by_cases h : i = a
  · subst i
    simp [slope_tip]
  split_ifs <;> first | omega | ring

lemma wall_flux (hn : 3 ≤ n) (ha : 2*a < n) (K : ℝ) (i : ℕ) :
    dd n (wall n K a) i =
      if 0 < i ∧ i ≤ a then force n K - base n K*i - alpha n*core n K a 0*spike a i
      else 0 := by
  by_cases h0 : i = 0
  · simp [dd,h0]
  by_cases h : i ≤ a
  · have hi : 0 < i := by omega
    have e := slope_eq hi n K a
    rw [dd,ite_eq_left (by omega),ite_eq_left ⟨hi,h⟩,wall,wall,
      ite_eq_left (by omega),show i-1+1=i by omega,spike]
    by_cases ht : i = a
    · subst i
      rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,core_left hn ha]
      rw [slope_next hn hi] at e
      linarith only [e,slope_tip n K a]
    · rw [ite_eq_left (by omega),ite_eq_right ht]
      linarith only [e]
  · rw [dd,ite_eq_right (by omega : ¬(0 < i ∧ i ≤ a))]
    simp [wall,show ¬ i-1 < a by omega,show ¬ i < a by omega]

lemma wall_op (hn : 3 ≤ n) (ha : 2*a < n) (K : ℝ) (i : ℕ) :
    op n (wall n K a) i = force n K*spike 0 i -
      (if i < a then base n K else 0) - gap n K a * spike a i +
      alpha n*core n K a 0 * lip a i := by
  rw [op,wall_flux hn ha,wall_flux hn ha,Nat.cast_add,Nat.cast_one]
  unfold lip spike gap
  by_cases h0 : i = 0
  · subst i
    rw [Nat.cast_zero]
    split_ifs <;> try omega
    all_goals
      try rw [show a = 0 by omega, Nat.cast_zero]
      try rw [show a = 1 by omega, Nat.cast_one]
      ring
  by_cases he : i = a
  · subst i
    split_ifs <;> first | omega | ring
  split_ifs <;> first | omega | ring

/- VI. Extending the screened solution by zero and matching boundary jumps. -/

def both (n : ℕ) (f : Seq) : Seq := fun i => f i + rev n f i

def pad (n : ℕ) (K : ℝ) (a : ℕ) : Seq := fun i =>
  if a ≤ i ∧ i < n-a then core n K a (i-a) else 0

lemma op_both (hi : i < n) (f : Seq) :
    op n (both n f) i = op n f i + op n f (n-1-i) := by
  unfold both
  rw [op_add,op_rev hi]

lemma both_flip (hi : i < n) (f : Seq) : both n f (n-1-i) = both n f i := by
  simp only [both,rev,show n-1-(n-1-i)=i by omega,add_comm]

lemma on_interval (ha : 2*a < n) (hj : j < n-2*a) :
    both n (spike a) (a+j) = ends (n-2*a) j ∧
    both n (lip a) (a+j) = (if 0 < a then ends (n-2*a) j else 0) := by
  unfold both rev lip spike ends
  unfold spike
  constructor
  · split_ifs <;> first | omega | ring
  · by_cases h : 0 < a
    · simp only [h,↓reduceIte, show a+j ≠ a-1 by omega,show n-1-(a+j) ≠ a-1 by omega,
        sub_zero]
      split_ifs <;> first | omega | ring
    · simp [h]

lemma pad_value (ha : 2*a < n) (K : ℝ) (hj : j < n-2*a) :
    pad n K a (a+j) = core n K a j := by
  rw [pad,ite_eq_left (by omega),Nat.add_sub_cancel_left]

lemma pad_symm (hn : 3 ≤ n) (ha : 2*a < n) (K : ℝ) (hi : i < n) :
    pad n K a i = pad n K a (n-1-i) := by
  unfold pad
  by_cases h : a ≤ i ∧ i < n-a
  · rw [ite_eq_left h,ite_eq_left (by omega),core_symm hn ha K (by omega : i-a < n-2*a),
      show n-2*a-1-(i-a) = n-1-i-a by omega]
  · rw [ite_eq_right h,ite_eq_right (by omega)]

lemma design_pad (ha : 2*a < n) (K : ℝ) (hi : i < n) :
    design n K a i = pad n K a i - loss n K a * both n (spike a) i := by
  by_cases h : a ≤ i ∧ i < n-a
  · obtain ⟨j,hj,rfl⟩ : ∃ j < n-2*a, i = a+j := ⟨i-a,by omega,by omega⟩
    rw [design_inside ha K hj,pad_value ha K hj,(on_interval ha hj).1]
  · rw [design,pad,ite_eq_right h,ite_eq_right h]
    simp [both,rev,spike,show i ≠ a by omega, show n-1-i ≠ a by omega]

lemma core_op (hn : 3 ≤ n) (ha : 2*a < n) (K : ℝ) (hj : j < n-2*a) :
    core n K a j + alpha n*op (n-2*a) (core n K a) j =
      base n K - (gap n K a-loss n K a)*ends (n-2*a) j := by
  have h := (tip_screen hn ha).solve j hj
  unfold core
  rw [op_sub,op_mul]
  have ez : op (n-2*a) (fun _ => base n K) j = 0 := by simp [op,dd]
  rw [ez]
  linear_combination -(gap n K a-loss n K a)*h

lemma pad_inside (hn : 3 ≤ n) (ha : 2*a < n) (K : ℝ) (hj : j < n-2*a) :
    pad n K a (a+j) + alpha n * op n (pad n K a) (a+j) =
      base n K - (gap n K a - loss n K a)*both n (spike a) (a+j) +
        alpha n * core n K a 0 * both n (lip a) (a+j) := by
  rw [inner (by omega : n=a+(n-2*a)+a) hj (core n K a) (pad n K a) (fun _ h => pad_value ha K h),
    pad_value ha K hj,(on_interval ha hj).1,(on_interval ha hj).2,core_right hn ha]
  have e := core_op hn ha K hj
  by_cases h : 0 < a
  · have h1 : pad n K a (a-1) = 0 := by rw [pad,ite_eq_right (by omega)]
    have h2 : pad n K a (a+(n-2*a)) = 0 := by rw [pad,ite_eq_right (by omega)]
    rw [ite_eq_left h,ite_eq_left h,h1,h2]
    unfold ends at *
    linarith only [e]
  · rw [ite_eq_right h,ite_eq_right h]
    linarith only [e]

lemma pad_left (ha : 2*a < n) (K : ℝ) (hi : i < a) :
    pad n K a i + alpha n*op n (pad n K a) i =
      0 - (gap n K a-loss n K a)*both n (spike a) i +
        alpha n * core n K a 0 * both n (lip a) i := by
  have e : pad n K a i = 0 := by rw [pad,ite_eq_right (by omega)]
  have em : pad n K a (i-1) = 0 := by rw [pad,ite_eq_right (by omega)]
  rw [op_sides (by omega : i < n),e,em,ite_eq_left (by omega : i+1 < n)]
  simp only [both,rev,spike,lip,show 0 < a by omega,show i ≠ a by omega,show n-1-i ≠ a by omega,
    show n-1-i ≠ a-1 by omega, ↓reduceIte, sub_self,ite_self]
  by_cases h : i+1=a
  · rw [h, show pad n K a a = core n K a 0 from pad_value ha K (by omega : 0 < n-2*a),
      ite_eq_left (by omega : i=a-1)]
    ring
  · have ep : pad n K a (i+1) = 0 := by rw [pad,ite_eq_right (by omega)]
    rw [ep,ite_eq_right (by omega : i ≠ a-1)]
    ring

lemma pad_op (hn : 3 ≤ n) (ha : 2*a < n) (K : ℝ) (hi : i < n) :
    pad n K a i + alpha n*op n (pad n K a) i =
      (if a ≤ i ∧ i < n-a then base n K else 0) -
        (gap n K a-loss n K a)*both n (spike a) i +
        alpha n * core n K a 0 * both n (lip a) i := by
  by_cases h : a ≤ i ∧ i < n-a
  · rw [ite_eq_left h]
    obtain ⟨j,hj,rfl⟩ : ∃ j < n-2*a, i = a+j := ⟨i-a,by omega,by omega⟩
    exact pad_inside hn ha K hj
  rw [ite_eq_right h]
  by_cases hl : i < a
  · exact pad_left ha K hl
  have e := pad_left ha K (by omega : n-1-i < a)
  have er : op n (pad n K a) i = op n (rev n (pad n K a)) i :=
    op_congr hi (fun _ hj => pad_symm hn ha K hj)
  rw [op_rev hi] at er
  rw [both_flip hi,both_flip hi,← pad_symm hn ha K hi,← er] at e
  exact e

lemma both_wall (hn : 3 ≤ n) (ha : 2*a < n) (K : ℝ) (hi : i < n) :
    op n (both n (wall n K a)) i =
      force n K * ends n i - base n K +
      (if a ≤ i ∧ i < n-a then base n K else 0) - gap n K a * both n (spike a) i +
        alpha n * core n K a 0 * both n (lip a) i := by
  have e : spike 0 (n-1-i) = spike (n-1) i := by
    unfold spike
    split_ifs <;> first | omega | rfl
  rw [op_both hi,wall_op hn ha,wall_op hn ha,e]
  unfold both rev ends
  split_ifs <;> first | omega | ring

def dual (n : ℕ) (K : ℝ) (a : ℕ) : Seq := both n (well n K a)

lemma dual_bilap (hn : 3 ≤ n) (ha : 2*a < n) (K : ℝ) (hi : i < n) :
    op n (op n (dual n K a)) i = design n K a i + alpha n * op n (design n K a) i -
      base n K + force n K*ends n i := by
  have hw (j) (hj : j < n) : op n (dual n K a) j =
      both n (wall n K a) j - alpha n * loss n K a * both n (spike a) j := by
    rw [dual,op_both hj,well_op ha,well_op ha]
    unfold both rev
    ring
  rw [op_congr hi hw,op_sub,op_mul,both_wall hn ha K hi,design_pad ha K hi,
    op_congr hi (fun _ hj => design_pad ha K hj),op_sub,op_mul]
  linarith only [pad_op hn ha K hi]

lemma dual_min (hn : 3 ≤ n) (hK : 0 < K) (hf : First n K a) :
    supportTest (view n (design n K a)) (view n (dual n K a)) := by
  intro i j h
  change 0 < design n K a i.val at h
  have e : ¬(i.val < a ∨ n-1-i.val < a) := fun e => h.ne' (design_off i.isLt e K)
  change well n K a i.val + well n K a (n-1-i.val) ≤
    well n K a j.val + well n K a (n-1-j.val)
  rw [well_zero (by omega : a ≤ i.val),well_zero (by omega : a ≤ n-1-i.val),add_zero]
  exact add_nonneg (well_nn hn hK hf _) (well_nn hn hK hf _)

/- VII. Return to the variance defined by the two moment equations. -/
lemma ends_total (hn : 0 < n) : (∑ i : Fin n, ends n i.val) = 2 := by
  rw [Fin.sum_univ_eq_sum_range (ends n)]
  unfold ends spike
  rw [sum_add_distrib]
  norm_num [sum_ite_eq',mem_range,hn,show n-1 < n by omega]

lemma dual_eq (hn : 3 ≤ n) (ha : 2*a < n) (K : ℝ) (i : Fin n) :
    lap (path n) (lap (path n) (view n (dual n K a))) i =
    view n (design n K a) i + alpha n * lap (path n) (view n (design n K a)) i -
      base n K + force n K * ends n i.val := by
  rw [lap_view, lap_view, lap_view]
  exact dual_bilap hn ha K i.isLt

lemma design_mass (hn : 3 ≤ n) (hK : 0 < K) (hf : First n K a) :
    Mass (view n (design n K a)) K := by
  refine ⟨fun i => design_nn hn hK hf i.isLt, ?_⟩
  have h := lap_total (connected n) (lap (path n) (view n (dual n K a)))
  simp_rw [dual_eq hn hf.1] at h
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    lap_total (connected n),ends_total (by omega),const_sum,Fintype.card_fin] at h
  linarith only [h,budget hn K]

lemma flat_bilap {V : Type} [Fintype V] [Nonempty V] {c : Weights V} (hc : Network c)
    (f : Vec V) (h : ∀ i, lap c (lap c f) i = 0) : Flat f := by
  have he (i : V) : lap c f i = 0 := by
    have hs := lap_total hc f
    have hh : (∑ j : V, lap c f j) = (∑ _j : V, lap c f i) :=
      sum_congr rfl fun j _ => constant_of_harmonic hc h i j
    rw [hh,const_sum] at hs
    exact (mul_eq_zero.mp hs).resolve_left (order_pos V).ne'
  exact fun i j => constant_of_harmonic hc he j i

lemma price_test (hn : 3 ≤ n) (hK : 0 < K) (hf : First n K a) :
    supportTest (view n (design n K a)) (price (hits n) K (view n (design n K a))) := by
  have hn' : (0:ℝ) < n := by positivity
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let x := view n (design n K a)
  let z := view n (dual n K a)
  let p := price (hits n) K x
  let d := fun i => p i - 2*n*z i
  have hd (i : Fin n) : lap (path n) (lap (path n) d) i = 0 := by
    have hw : lap (path n) d =
        fun i => lap (path n) p i - (2*n:ℝ)*lap (path n) z i := by
      funext j
      unfold d
      rw [lap_sub,lap_scale]
    rw [hw,lap_sub,lap_scale]
    have hp := price_lap (connected n) (hits_response n) (design_mass hn hK hf) i
    rw [score_second hn, path_scale,Fintype.card_fin] at hp
    unfold p x z
    rw [hp,dual_eq hn hf.1]
    unfold base force
    field_simp
    ring
  have h := flat_bilap (connected n) d hd
  intro i j hi
  have he : p i - 2*n*z i = p j - 2*n*z j := h i j
  have hm : z i ≤ z j := dual_min hn hK hf i j hi
  change p i ≤ p j
  linarith only [he,mul_le_mul_of_nonneg_left hm hn'.le]

theorem solution : PorePathTarget := by
  intro n hn
  have hc := connected n
  have ht := hits_response n
  have h := end_bounds hn
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  refine ⟨hc,response_exists hc _,?_,h.1,h.2.1,h.2.2,?_⟩
  · intro T he
    rw [response_unique hc he ht]
    exact ⟨path_scale n,score_second hn⟩
  intro K β hK hb
  refine ⟨choose_interval hn hK, ?_⟩
  intro a hf x
  have hm := design_mass hn hK hf
  have ho := (exact_support hc ht hb hK hm).mpr (price_test hn hK hf)
  refine ⟨hm, ?_, fun _ hi => design_symm hn hf.1 K hi, fun _ hi he => design_off hi he K,
    fun _ _ hl hr => design_strict hn hK hf hl hr, design_edge hn hf.1 K, activation hn hf⟩
  intro y
  exact ⟨fun hy => (unique_minimum hc ht hb hK).unique hy ho, fun e => e.symm ▸ ho⟩

end
end PorePath
