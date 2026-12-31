module

public import SurfacePath.Target
import Mathlib.Tactic

@[expose] public section

namespace SurfacePath

noncomputable section
open PoreCriterion BoundaryBands Finset

/- I. Fixed absorbing sets on general finite conductance networks. -/
section Fixed

variable {V : Type} [Fintype V] {c : Weights V} {E : Finset V}
  {T X Y U W Z H f g x y z : Vec V} {β : ℝ}

lemma exists_passage (hc : Network c) (he : E.Nonempty) (β : ℝ) (x : Vec V) :
    ∃! P : Vec V × Vec V, Passage c E β x P.1 P.2 := by
  obtain ⟨X,hX,_⟩ := grounded_exists hc he (fun i => 1+x i)
  obtain ⟨U,hU,_⟩ := grounded_exists hc he (forcing β x X)
  refine ⟨(X,U),⟨hX,hU⟩,?_⟩
  rintro ⟨Y,W⟩ ⟨hY,hW⟩
  have e : Y = X := grounded_unique hc he hY hX
  subst Y
  exact Prod.ext rfl (grounded_unique hc he hW hU)

lemma pair_grounded (hx : Grounded c E f X) (hy : ∀ i ∈ E, Y i = 0) :
    pair Y (lap c X) = pair Y f := by
  unfold pair
  refine sum_congr rfl ?_
  intro i _
  by_cases hi : i ∈ E
  · rw [hy i hi, zero_mul, zero_mul]
  · rw [hx.2 i hi]

lemma swap (hc : Network c) (hx : Grounded c E f X) (hy : Grounded c E g Y) :
    pair X g = pair Y f := by
  rw [← pair_grounded hy hx.1,adjoint hc, pair_grounded hx hy.1]

lemma average (hc : Network c) (ht : Grounded c E (fun _ => 1) T)
    (hx : Grounded c E f X) : avg X = pair T f / Fintype.card V := by
  rw [swap hc ht hx]
  simp [avg,pair]

lemma avg_sub (X Y : Vec V) : avg (fun i => X i - Y i) = avg X - avg Y := by
  simp only [avg,sum_sub_distrib,sub_div]

lemma avg_blend (X Y : Vec V) (t : ℝ) :
    avg (blend t X Y) = (1-t)*avg X+t*avg Y := by
  unfold avg blend
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  ring

lemma diff_grounded (hx : Grounded c E (fun i => 1+x i) X)
    (hy : Grounded c E (fun i => 1+y i) Y) :
    Grounded c E (fun i => y i - x i) (fun i => Y i-X i) := by
  constructor
  · intro i hi
    simp [hx.1 i hi,hy.1 i hi]
  · intro i hi
    rw [lap_sub,hx.2 i hi,hy.2 i hi]
    ring

lemma combine_grounded (hx : Grounded c E (fun i => 1+x i) X)
    (hy : Grounded c E (fun i => 1+y i) Y) (t : ℝ) :
    Grounded c E (fun i => 1+blend t x y i) (blend t X Y) := by
  constructor
  · intro i hi
    simp [blend,hx.1 i hi,hy.1 i hi]
  · intro i hi
    unfold blend
    rw [lap_add,lap_scale,lap_scale,hx.2 i hi,hy.2 i hi]
    ring

lemma square_id (c : Weights V) (z : Vec V) (i : V) :
    2*z i*lap c z i = lap c (fun j => z j^2) i + ∑ j, c i j*(z i-z j)^2 := by
  unfold lap
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

def signed (T f z : Vec V) := ∑ i, T i * f i * z i

lemma variance_energy (hc : Network c) (ht : Grounded c E (fun _ => 1) T)
    (hz : Grounded c E f z) :
    2*signed T f z = (∑ i, z i^2) + raw c T z := by
  have e : 2*signed T f z =
      pair T (lap c (fun i => z i^2)) + raw c T z := by
    unfold signed pair raw
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    rw [← mul_add,← square_id]
    by_cases hi : i ∈ E
    · simp [ht.1 i hi]
    · rw [hz.2 i hi]
      ring
  have ez (i) (hi : i ∈ E) : (fun i => z i^2) i = 0 := by simp [hz.1 i hi]
  rw [e,adjoint hc, pair_grounded ht ez]
  simp [pair]

variable [Nonempty V]

local notation "N" => (Fintype.card V : ℝ)

lemma centered (z : Vec V) :
    ∑ i, (z i - avg z)^2 = (∑ i, z i^2) - N * avg z ^ 2 := by
  have he : (∑ i, z i) = avg z * N := (div_mul_cancel₀ _ (order_pos V).ne').symm
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    const_sum,he]
  ring

lemma penalty_id (hc : Network c) (ht : Grounded c E (fun _ => 1) T)
    (hz : Grounded c E f z) :
    penalty c T z = 2*signed T f z / N - avg z ^ 2 := by
  rw [penalty, centered,variance_energy hc ht hz]
  have hp := order_pos V
  field_simp
  ring

lemma sign (hc : Network c) (he : E.Nonempty) (ht : Grounded c E (fun _ => 1) T)
    (hz : Grounded c E f z) :
    0 ≤ penalty c T z ∧ (penalty c T z = 0 ↔ ∀ i, i ∉ E → f i = 0) := by
  have hp := order_pos V
  have hu := minimum_principle hc he T ht.1 (fun i hi => (ht.2 i hi).symm ▸ zero_le_one)
  have hr : 0 ≤ raw c T z := sum_nonneg fun i _ => mul_nonneg (hu i)
    (sum_nonneg fun j _ => mul_nonneg (hc.1 i j) (sq_nonneg _))
  have hs : 0 ≤ ∑ i, (z i - avg z)^2 := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨div_nonneg (add_nonneg hs hr) hp.le,?_⟩
  constructor
  · intro h
    rw [penalty,div_eq_zero_iff] at h
    have e : (∑ i, (z i-avg z)^2) = 0 := by linarith only [hs,hr,h.resolve_right hp.ne']
    have hcst (i : V) : z i = avg z := by
      have hh := (sum_eq_zero_iff_of_nonneg
        (fun i (_ : i ∈ (univ : Finset V)) => sq_nonneg (z i-avg z))).mp e i (mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
    intro i hi
    rw [← hz.2 i hi]
    unfold lap
    exact sum_eq_zero fun j _ => by rw [hcst i,hcst j,sub_self,mul_zero]
  · intro h
    have hg : Grounded c E f (fun _ => 0) := by
      refine ⟨by simp,fun i hi => ?_⟩
      simp [lap,h i hi]
    rw [grounded_unique hc he hz hg]
    simp [penalty,avg,raw]

omit [Nonempty V] in
lemma second (hc : Network c) (ht : Grounded c E (fun _ => 1) T)
    (hx : Passage c E β x X U) :
    avg U = 2 * (signed T (fun i => 1+x i) X + β * pair T x) / N := by
  rw [average hc ht hx.2]
  unfold signed pair
  rw [mul_sum,← sum_add_distrib,mul_sum]
  exact congrArg (· / N) (sum_congr rfl fun i _ => by unfold forcing; ring)

omit [Nonempty V] in
lemma signed_mix (T x y X Y : Vec V) (t : ℝ) :
    signed T (fun i => 1+blend t x y i) (blend t X Y) + β*pair T (blend t x y) =
      (1-t)*(signed T (fun i => 1+x i) X + β*pair T x) +
      t*(signed T (fun i => 1+y i) Y + β*pair T y) -
      t*(1-t)*signed T (fun i => y i-x i) (fun i => Y i-X i) := by
  unfold signed pair blend
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma grounded_curvature : GroundedCurvature := by
  intro V _ _ c E hc he β x
  refine ⟨exists_passage hc he β x,?_⟩
  intro T X U ht hx
  refine ⟨average hc ht hx.1,?_⟩
  intro y Y W hy z
  have hz := diff_grounded hx.1 hy.1
  have hp := sign hc he ht hz
  refine ⟨hp.1,by simpa only [sub_eq_zero] using hp.2,?_⟩
  intro t Z A ha
  have hm := grounded_unique hc he ha.1 (combine_grounded hx.1 hy.1 t)
  subst Z
  unfold scatter
  rw [second hc ht ha,second hc ht hx,second hc ht hy,avg_blend,signed_mix,
    show penalty c T z = _ from penalty_id hc ht hz,avg_sub]
  ring

end Fixed

/- II. Layer geometry and the empty passage time. -/

variable {n m : ℕ} {i j k l : Fin m} {c : Channel n m} {K B β : ℝ}

lemma m_pos (c : Channel n m) : 0 < m := by have := c.size; omega
lemma n_pos (c : Channel n m) : 0 < n := by have := c.size; have := c.valid; omega
lemma ports_pos (c : Channel n m) : 0 < (c.ports:ℝ) := by
  have h : c.ports = 1 ∨ c.ports = 2 := by have := c.valid; omega
  rcases h with h|h <;> norm_num [h]

lemma number (c : Channel n m) : order c * c.ports = n :=
  div_mul_cancel₀ _ (ports_pos c).ne'

lemma order_pos' (c : Channel n m) : 0 < order c :=
  div_pos (by exact_mod_cast n_pos c) (ports_pos c)

lemma order_options (c : Channel n m) :
    (order c = m ∧ n+1 ≠ 2*m) ∨ (order c = (m:ℝ)-1/2 ∧ n+1=2*m) := by
  have h := c.size
  rcases c.valid with ⟨hu,hn⟩|⟨hu,hn|hn⟩
  · left
    exact ⟨by simp [order,hu,hn],by omega⟩
  · left
    refine ⟨?_,by omega⟩
    rw [order,hu,hn]; push_cast; ring
  · right
    have e : (n:ℝ)+1=2*m := by exact_mod_cast hn
    exact ⟨by rw [order,hu,Nat.cast_ofNat]; linarith,hn⟩

lemma span_bound (c : Channel n m) (i : Fin m) : (1:ℝ)/2 ≤ span c i := by
  have hi : (i.val:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
  unfold span
  rcases order_options c with h|h <;> linarith only [hi,h.1]

lemma span_inner (c : Channel n m) (hi : i.val+1 < m) : 1 < span c i := by
  have hh : (i.val:ℝ)+2 ≤ m := by exact_mod_cast (show i.val+2 ≤ m by omega)
  unfold span
  rcases order_options c with h|h <;> linarith only [hh,h.1]

lemma terminal_span (c : Channel n m) (hi : i.val+1=m) :
    span c i = 1 ∨ span c i = 1/2 := by
  have h : (i.val:ℝ)+1=m := by exact_mod_cast hi
  unfold span
  rcases order_options c with e|e
  · exact .inl (by linarith only [h,e.1])
  · exact .inr (by linarith only [h,e.1])

lemma weight_pos (c : Channel n m) (i : Fin m) : 0 < weight c i := by
  rw [weight]
  split
  · exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (span_bound c i)
  · exact one_pos

lemma clock_nn (c : Channel n m) (i : Fin m) : 0 ≤ clock c i := by
  have e := span_bound c i
  unfold span at e
  have h : 0 ≤ 2*order c-1-i.val := by linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  unfold clock
  positivity

lemma clock_inc (c : Channel n m) : StrictMono (clock c) := by
  intro i j hij
  have hd : (i.val:ℝ) < j.val := by exact_mod_cast hij
  have h := span_bound c j
  unfold span at h
  have hh : 0 < 2*order c-1-i.val-j.val := by linarith
  unfold clock
  linarith only [mul_pos (sub_pos.mpr hd) hh]

lemma clock_step (c : Channel n m) (h : i.val+1 = j.val) :
    clock c j - clock c i = span c j := by
  unfold clock span
  rw [← h,Nat.cast_add,Nat.cast_one]
  ring

def suffix (y : Row m) (i : Fin m) := ∑ j, if i ≤ j then y j else 0

lemma suffix_step (y : Row m) (he : i.val+1=j.val) : suffix y i = y i + suffix y j := by
  have e (k : Fin m) : (if i ≤ k then y k else 0) =
      (if k=i then y k else 0) + (if j ≤ k then y k else 0) := by
    split_ifs <;> first | omega | ring
  unfold suffix
  simp_rw [e,sum_add_distrib,Fintype.sum_ite_eq']

lemma suffix_last (y : Row m) (he : i.val+1=m) : suffix y i = y i := by
  unfold suffix
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ hj
    exact ite_eq_right (by omega)

lemma suffix_weight (c : Channel n m) (i : Fin m) : suffix (weight c) i = span c i := by
  by_cases he : i.val+1=m
  · rw [suffix_last _ he,weight,ite_eq_left he]
    rfl
  let j : Fin m := ⟨i.val+1,by omega⟩
  have hj : i.val+1=j.val := rfl
  rw [suffix_step _ hj,suffix_weight c j,weight,ite_eq_right he,span,span,← hj,
    Nat.cast_add,Nat.cast_one]
  ring
termination_by m-i.val

def poly (r : ℝ) := (r-1)*r*(2*r-1)/6

lemma suffix_clock (c : Channel n m) (i : Fin m) :
    suffix (product c (weight c)) i = span c i * clock c i + poly (span c i) := by
  by_cases he : i.val+1=m
  · rw [suffix_last _ he,product,weight,ite_eq_left he]
    change clock c i * span c i = _
    rcases terminal_span c he with e|e <;> rw [e] <;> unfold poly <;> ring
  let j : Fin m := ⟨i.val+1,by omega⟩
  have hj : i.val+1=j.val := rfl
  have hd : span c j = span c i-1 := by
    unfold span
    rw [← hj,Nat.cast_add,Nat.cast_one]; ring
  rw [suffix_step _ hj,suffix_clock c j,product,weight,ite_eq_right he,
    show clock c j = clock c i + span c j by linarith only [clock_step c hj],hd]
  unfold poly
  ring
termination_by m-i.val

lemma integrate_step (y : Row m) (h : i.val+1=j.val) :
    integrate y j - integrate y i = suffix y j := by
  unfold integrate suffix
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  unfold kern
  by_cases e : j ≤ k
  · rw [ite_eq_left e,min_eq_left (show j.val ≤ k.val by omega),
      min_eq_left (show i.val ≤ k.val by omega),← h,Nat.cast_add,Nat.cast_one]
    ring
  · rw [ite_eq_right e,min_eq_right (show k.val ≤ j.val by omega),
      min_eq_right (show k.val ≤ i.val by omega),sub_self]

lemma integrate_zero (y : Row m) (hi : i.val=0) : integrate y i = 0 := by
  simp [integrate,kern,hi]

lemma integrate_weight (c : Channel n m) : integrate (weight c) = clock c := by
  suffices he : ∀ i, integrate (weight c) i = clock c i from funext he
  intro i
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
  induction i using Fin.induction with
  | zero => simp [integrate,kern,clock]
  | succ i ih =>
    have h : i.castSucc.val+1=i.succ.val := rfl
    have e := integrate_step (weight c) h
    rw [suffix_weight,ih] at e
    linarith only [e,clock_step c h]

/- III. Slopes of the marginal cost in the mean coordinate. -/

lemma charge_step (c : Channel n m) (lo : Fin m) (y : Row m) (h : i.val+1=j.val) :
    sec (grid c lo) (charge c y) i j =
      integrate y i + (clock c j * suffix y j + suffix (product c y) j)/span c j := by
  have hd : 0 < span c j := by linarith [span_bound c j]
  change (charge c y j - charge c y i)/(clock c j-clock c i) = _
  rw [clock_step c h]
  have he := integrate_step y h
  have hw := integrate_step (product c y) h
  unfold charge
  rw [show clock c i = clock c j-span c j by linarith only [clock_step c h],
    show integrate y j = integrate y i + suffix y j by linarith only [he],
    show integrate (product c y) j = integrate (product c y) i + suffix (product c y) j by
      linarith only [hw]]
  field_simp
  ring

lemma empty_sec (c : Channel n m) (lo : Fin m) (h : i.val+1=j.val) :
    sec (grid c lo) (charge c (weight c)) i j =
      3*clock c j-span c j+(span c j-1)*(2*span c j-1)/6 := by
  have hd : 0 < span c j := by linarith [span_bound c j]
  rw [charge_step _ _ _ h,integrate_weight,suffix_weight,suffix_clock,
    show clock c i = clock c j - span c j by linarith only [clock_step c h]]
  unfold poly
  field_simp
  ring

lemma shift (c : Channel n m) (h : i.val+1=j.val) : span c j = span c i-1 := by
  unfold span
  rw [← h,Nat.cast_add,Nat.cast_one]
  ring

lemma empty_change (c : Channel n m) (lo : Fin m) (h : i.val+1=j.val) (e : j.val+1=k.val) :
    sec (grid c lo) (charge c (weight c)) j k -
    sec (grid c lo) (charge c (weight c)) i j = (grid c lo).bias j := by
  rw [empty_sec c lo h,empty_sec c lo e,
    show clock c k = clock c j + span c k by linarith only [clock_step c e],shift c e]
  simp only [grid]
  ring

lemma tail_eq (c : Channel n m) (lo : Fin m) (y : Row m) (h : j.val+1=k.val) :
    tail (grid c lo) y j =
      2*suffix y k + (clock c j*suffix y k+suffix (product c y) k)/(span c j*(span c j-1)) := by
  unfold tail suffix product
  rw [mul_sum,mul_sum,← sum_add_distrib,sum_div,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  simp only [show k ≤ l ↔ j < l by omega]
  split
  · simp only [grid]
    ring
  · ring

lemma charge_change (c : Channel n m) (lo : Fin m) (y : Row m)
    (h : i.val+1=j.val) (e : j.val+1=k.val) :
    sec (grid c lo) (charge c y) j k - sec (grid c lo) (charge c y) i j =
    - (grid c lo).diag j * y j + tail (grid c lo) y j := by
  have hd := span_inner c (by omega : j.val+1 < m)
  have hu : 0 < span c j := by linarith
  have hv : 0 < span c j-1 := by linarith
  have he := integrate_step y h
  rw [charge_step c lo y e,charge_step c lo y h,tail_eq c lo y e,
    show integrate y j = integrate y i + suffix y j by linarith only [he],
    suffix_step y e,suffix_step (product c y) e,
    show clock c k = clock c j + span c k by linarith only [clock_step c e],shift c e]
  simp only [grid,product]
  field_simp
  ring

lemma tip_add (c : Channel n m) (y : Row m) (i : Fin m) :
    marginal c y i = charge c (weight c) i + charge c y i := by
  unfold marginal charge integrate product load
  simp only [mul_add,sum_add_distrib]
  ring

lemma law_slope (c : Channel n m) (lo : Fin m) (y : Row m)
    (h : i.val+1=j.val) (e : j.val+1=k.val) :
    sec (grid c lo) (marginal c y) j k - sec (grid c lo) (marginal c y) i j =
      jump (grid c lo) y j := by
  have ha (i j : Fin m) : sec (grid c lo) (marginal c y) i j =
      sec (grid c lo) (charge c (weight c)) i j + sec (grid c lo) (charge c y) i j := by
    unfold sec
    rw [tip_add,tip_add]
    ring
  rw [ha,ha,jump]
  linarith only [empty_change c lo h e,charge_change c lo y h e]

lemma reciprocity (u v : Row m) : pair u (integrate v) = pair (integrate u) v := by
  unfold pair integrate
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [show kern j i = kern i j by simp [kern,min_comm]]
  ring

lemma cost_variation (c : Channel n m) (y v : Row m) :
    ∃ q : ℝ, ∀ t : ℝ, cost c (changeAt y v t) =
      cost c y + t * pair (marginal c y) v + t^2*q := by
  refine ⟨pair (product c v) (integrate v),?_⟩
  intro t
  have he (i : Fin m) : integrate (load c (changeAt y v t)) i =
      integrate (load c y) i + t*integrate v i := by
    unfold integrate load changeAt
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hp : pair (marginal c y) v =
      pair (product c v) (integrate (load c y)) + pair (product c (load c y)) (integrate v) := by
    rw [reciprocity (product c (load c y)) v]
    unfold pair marginal charge
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold product; ring
  rw [hp]
  unfold cost pair
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [he]
  unfold product load changeAt
  ring

lemma diag_positive (c : Channel n m) (lo : Fin m)
    (hi : Internal (grid c lo) i) :
    0 < (grid c lo).bias i ∧ 0 < (grid c lo).diag i := by
  have h := span_inner c hi.2
  have hl := hi.1
  let j : Fin m := ⟨i.val-1,by omega⟩
  have he : j.val+1=i.val := by unfold j; simp; omega
  have hm := clock_step c he
  simp only [grid]
  exact ⟨by linarith,div_pos (by linarith [clock_nn c j]) (by linarith)⟩

lemma layer_law (c : Channel n m) (lo : Fin m) :
    Law (grid c lo) (cost c) (marginal c) := by
  refine ⟨clock_inc c, fun _ h => diag_positive c lo h, ?_, ?_, cost_variation c,
    fun y _ _ _ _ h e => law_slope c lo y h e⟩
  · intro i hi j _
    have h := span_inner c hi.2
    have h0 : 0 < span c i := by linarith
    have h1 : 0 < span c i - 1 := by linarith
    simp only [grid]
    exact add_nonneg (by norm_num)
      (div_nonneg (add_nonneg (clock_nn c i) (clock_nn c j)) (mul_pos h0 h1).le)
  · unfold cost pair integrate product load
    fun_prop

/- IV. Capacity thresholds decrease strictly with depth. -/

lemma diagonal (c : Channel n m) (lo : Fin m) (i : Fin m) :
    (grid c lo).diag i =
      (order c*(order c-1) - span c i ^ 2)/span c i := by
  simp only [grid,clock,span]
  ring

lemma threshold_decreases (c : Channel n m) (lo : Fin m)
    (hi : Internal (grid c lo) i) (hj : Internal (grid c lo) j) (h : i < j) :
    threshold (grid c lo) j < threshold (grid c lo) i := by
  have h1 := diag_positive c lo hi
  have h2 := diag_positive c lo hj
  have he : span c j < span c i := sub_lt_sub_left
    (by exact_mod_cast (show i.val < j.val from h)) (order c)
  have hs : 0 < span c j := by linarith [span_bound c j]
  have hpi : 0 < span c i := hs.trans he
  have hb : (grid c lo).bias j < (grid c lo).bias i := by simp only [grid]; linarith
  have hd : (grid c lo).diag i < (grid c lo).diag j := by
    rw [diagonal,diagonal]
    have hv : 0 < order c*(order c-1)-span c i^2 :=
      by
        have e := (lt_div_iff₀ hpi).mp (show 0 <
          (order c*(order c-1)-span c i^2)/span c i by rw [← diagonal c lo]; exact h1.2)
        simpa using e
    rw [div_lt_div_iff₀ hpi hs]
    exact (mul_lt_mul_of_pos_left he hv).trans (mul_lt_mul_of_pos_right
      (sub_lt_sub_left (by nlinarith : span c j ^ 2 < span c i ^ 2) _) hpi)
  rw [threshold,threshold,div_lt_div_iff₀ h2.2 h1.2]
  exact (mul_lt_mul_of_pos_right hb h1.2).trans (mul_lt_mul_of_pos_left hd h1.1)

lemma threshold_close (c : Channel n m) (lo : Fin m) (hi : Internal (grid c lo) i)
    (e : i.val+2=m) :
    c.ports * threshold (grid c lo) i =
        if n+1=2*m then (28:ℝ)/(n*((n:ℝ)-2)-9)
        else c.ports * (7:ℝ)/(order c*(order c-1)-4) := by
  have he : (i.val:ℝ)+2=m := by exact_mod_cast e
  have h := (diag_positive c lo hi).2
  rw [threshold,diagonal]
  rw [diagonal] at h
  change (c.ports:ℝ) * ((7*(2*span c i-1)/6) /
    ((order c*(order c-1)-span c i^2)/span c i)) = _
  rcases order_options c with ⟨ho,ho'⟩|⟨ho,ho'⟩
  · have hs : span c i = 2 := by unfold span; linarith
    rw [ite_eq_right ho',hs,div_div_eq_mul_div]
    norm_num
    ring
  · have hs : span c i = 3/2 := by unfold span; linarith
    have hsize := c.size
    have hp : c.ports = 2 := by have := c.valid; omega
    rw [ite_eq_left ho',hs,div_div_eq_mul_div,hp,order,hp,Nat.cast_ofNat]
    rw [show (n:ℝ)/2*(n/2-1:ℝ)-(3/2:ℝ)^2 = ((n:ℝ)*(n-2:ℝ)-9)/4 by ring]
    rw [div_div_eq_mul_div]
    ring

/- V. Folding the physical vertices. Each pair contributes once per surface. -/

lemma depth_left (c : Channel n m) (i : Fin m) : depth c (left c i) = i := by
  apply Fin.ext
  simp only [depth,left]
  have := c.valid
  split <;> omega

lemma depth_right (c : Channel n m) (i : Fin m) : depth c (right c i) = i := by
  apply Fin.ext
  simp only [depth,right]
  have := c.valid
  split_ifs <;> omega

lemma fiber (c : Channel n m) (v : Fin n) (i : Fin m) :
    depth c v = i ↔ v = left c i ∨ v = right c i := by
  constructor
  · rw [Fin.ext_iff,Fin.ext_iff (a:=v) (b:=left c i), Fin.ext_iff (a:=v) (b:=right c i)]
    simp only [depth,left,right]
    have := c.valid
    split_ifs <;> omega
  · rintro (rfl|rfl)
    · exact depth_left c i
    · exact depth_right c i

lemma fiber_weight (c : Channel n m) (i : Fin m) :
    (c.ports:ℝ)*weight c i = if left c i = right c i then 1 else 2 := by
  have hu := c.size
  rcases c.valid with ⟨hp,hn⟩|⟨hp,hn|hn⟩
  · have e : left c i = right c i := by ext; simp [left,right,hp]
    rw [ite_eq_left e,weight,order,hp,hn]
    split
    · have h : (i.val:ℝ)+1=m := by exact_mod_cast (show i.val+1=m by assumption)
      push_cast; linarith
    · norm_num
  · have e : left c i ≠ right c i := by
      rw [Ne,Fin.ext_iff]
      simp [left,right,hp]
      omega
    rw [ite_eq_right e,weight,order,hp,hn]
    split
    · have h : (i.val:ℝ)+1=m := by exact_mod_cast (show i.val+1=m by assumption)
      push_cast; linarith
    · norm_num
  · have e : left c i = right c i ↔ i.val+1=m := by
      rw [Fin.ext_iff]; simp [left,right,hp]; omega
    have hn' : (n:ℝ)+1=2*m := by exact_mod_cast hn
    simp only [weight,order,hp,e,Nat.cast_ofNat]
    split
    · have h : (i.val:ℝ)+1=m := by exact_mod_cast (show i.val+1=m by assumption)
      linarith
    · ring

lemma fiber_sum (c : Channel n m) (x : Row n) (i : Fin m) :
    (∑ v, if depth c v=i then x v else 0) = c.ports*fold c x i := by
  rw [fold,mul_div_assoc',← mul_assoc,fiber_weight]
  by_cases h : left c i=right c i
  · rw [ite_eq_left h]
    simp only [fiber,h,or_self,Fintype.sum_ite_eq']
    ring
  · have e (v : Fin n) : (if depth c v=i then x v else 0) =
        (if v=left c i then x v else 0) + (if v=right c i then x v else 0) := by
      simp only [fiber]
      split_ifs <;> first | omega | ring
    rw [ite_eq_right h]
    simp_rw [e,sum_add_distrib,Fintype.sum_ite_eq']
    ring

lemma pull_pair (c : Channel n m) (v : Row m) (x : Row n) :
    pair (pull c v) x = c.ports*pair v (fold c x) := by
  unfold pair
  rw [mul_sum]
  have e (i : Fin m) : c.ports*(v i * fold c x i) =
      ∑ j, if depth c j = i then v i*x j else 0 := by
    rw [mul_left_comm,← fiber_sum,mul_sum]
    exact sum_congr rfl fun j _ => by rw [mul_ite,mul_zero]
  simp_rw [e]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by simp [pull]

lemma fold_total (c : Channel n m) (x : Row n) : ∑ i, x i = c.ports * ∑ j, fold c x j := by
  simpa [pull,pair] using pull_pair c (fun _ => 1) x

lemma fold_lift (c : Channel n m) (y : Row m) : fold c (lift c y) = y := by
  funext i
  have h := weight_pos c i
  rw [fold,lift,lift,depth_left,depth_right]
  field_simp
  ring

lemma lift_load (c : Channel n m) (y : Row m) :
    lift c (load c y) = fun i => 1 + lift c y i := by
  funext i
  simp only [lift,load,add_div,div_self (weight_pos c _).ne']

lemma sinks (c : Channel n m) : (outlets c).Nonempty := by
  exact ⟨left c ⟨0,m_pos c⟩,by simp [outlets,depth_left]⟩

lemma at_sink (c : Channel n m) (v : Fin n) : v ∈ outlets c ↔ (depth c v).val=0 := by
  simp [outlets]

/- VI. Green functions on the actual path, with the specified sinks. -/

def lookup (u : Row n) : PorePath.Seq := fun r => if h : r < n then u ⟨r,h⟩ else 0

lemma lookup_value (u : Row n) (v : Fin n) : lookup u v.val = u v := by
  simp [lookup]

lemma physical_op (u : Row n) (v : Fin n) :
    lap (PorePath.path n) u v = PorePath.op n (lookup u) v.val := by
  have e : PorePath.view n (lookup u) = u := funext (lookup_value u)
  have h := congrFun (PorePath.lap_view n (lookup u)) v
  rw [e] at h
  exact h

lemma mirror_op (c : Channel n m) (y : Row m) (i : Fin m) :
    lap (PorePath.path n) (pull c y) (right c i) =
      lap (PorePath.path n) (pull c y) (left c i) := by
  by_cases he : c.ports=1
  · have hl : right c i = left c i := by ext; simp [right,left,he]
    rw [hl]
  let f := lookup (pull c y)
  have e (j : ℕ) (hj : j < n) : f j = PorePath.rev n f j := by
    have hr : n-1-j < n := by omega
    simp only [f,PorePath.rev,lookup,dite_eq_left hj,dite_eq_left hr,pull]
    congr 1
    apply Fin.ext
    simp only [depth,ite_eq_right he]
    omega
  rw [physical_op,physical_op]
  change PorePath.op n f (right c i).val = PorePath.op n f (left c i).val
  have h : (right c i).val = n-1-(left c i).val := by simp [left,right,he]
  rw [h,← PorePath.op_rev (left c i).isLt,← PorePath.op_congr (left c i).isLt e]

lemma two_sides (u : Row n) (v w : Fin n) (hw : w.val+1=v.val) (d : ℝ)
    (he : ∀ z : Fin n, v.val+1=z.val → u v-u z=d)
    (hn : v.val+1=n → d=0) :
    lap (PorePath.path n) u v = u v-u w+d := by
  rw [physical_op,PorePath.op_sides v.isLt,lookup_value,ite_eq_left (by omega : 0 < v.val),
    show v.val-1=w.val by omega,lookup_value]
  by_cases h : v.val+1 < n
  · rw [ite_eq_left h]
    exact congrArg (u v - u w + ·) (by simpa [lookup,h] using he ⟨v.val+1,h⟩ rfl)
  · rw [ite_eq_right h,hn (by omega)]

lemma physical_inner (c : Channel n m) (y : Row m) (hi : 0 < i.val) (he : i.val+1 < m) :
    lap (PorePath.path n) (pull c (integrate y)) (left c i) = y i / weight c i := by
  let j : Fin m := ⟨i.val-1,by omega⟩
  let k : Fin m := ⟨i.val+1,he⟩
  have hj : j.val+1=i.val := by unfold j; simp; omega
  have hk : i.val+1=k.val := rfl
  rw [two_sides _ (left c i) (left c j) hj (-suffix y k)]
  · simp only [pull,depth_left,integrate_step y hj,weight,ite_eq_right he.ne,div_one]
    rw [suffix_step y hk]
    ring
  · intro v hv
    have e : v = left c k := Fin.ext hv.symm
    rw [e,pull,pull,depth_left,depth_left]
    linarith only [integrate_step y hk]
  · intro h
    have h' : (left c k).val < n := (left c k).isLt
    change i.val+1 < n at h'
    exact (h'.ne h).elim

lemma physical_last (c : Channel n m) (y : Row m) (hi : 0 < i.val) (he : i.val+1=m) :
    lap (PorePath.path n) (pull c (integrate y)) (left c i) = y i / weight c i := by
  let j : Fin m := ⟨i.val-1,by omega⟩
  have hj : j.val+1=i.val := by unfold j; simp; omega
  have hm : (i.val:ℝ)+1=m := by exact_mod_cast he
  have hu := c.size
  have hv := c.valid
  rw [two_sides _ (left c i) (left c j) hj (if n+1=2*m then y i else 0)]
  · simp only [pull,depth_left,integrate_step y hj,weight,ite_eq_left he,suffix_last _ he]
    rcases order_options c with ⟨e,h⟩|⟨e,h⟩
    · rw [ite_eq_right h,show order c-i.val=1 by linarith]; ring
    · rw [ite_eq_left h,show order c-i.val=1/2 by linarith]; ring
  · intro v h
    change i.val+1=v.val at h
    by_cases ht : n+1=2*m
    · have hp : depth c v = j := by
        apply Fin.ext
        simp only [depth]; split <;> omega
      rw [ite_eq_left ht,pull,pull,depth_left,hp]
      linarith only [integrate_step y hj,suffix_last y he]
    · have hp : depth c v = i := by
        apply Fin.ext
        simp only [depth]; split <;> omega
      rw [ite_eq_right ht,pull,pull,depth_left,hp,sub_self]
  · intro h
    change i.val+1=n at h
    exact ite_eq_right (by omega)

lemma physical_solution (c : Channel n m) (y : Row m) :
    Grounded (PorePath.path n) (outlets c) (lift c y) (pull c (integrate y)) := by
  constructor
  · intro v hv
    exact integrate_zero y ((at_sink c v).mp hv)
  · intro v hv
    have he : 0 < (depth c v).val :=
      Nat.pos_of_ne_zero (fun e => hv ((at_sink c v).mpr e))
    have hh : lap (PorePath.path n) (pull c (integrate y)) (left c (depth c v)) =
        y (depth c v) / weight c (depth c v) := by
      by_cases h : (depth c v).val+1=m
      · exact physical_last c y he h
      exact physical_inner c y he (by omega)
    change _ = y (depth c v) / weight c (depth c v)
    rw [← hh]
    have hv' : v = left c (depth c v) ∨ v = right c (depth c v) :=
      (fiber c v (depth c v)).mp rfl
    rcases hv' with h|h
    · exact congrArg (lap (PorePath.path n) (pull c (integrate y))) h
    · exact (congrArg (lap (PorePath.path n) (pull c (integrate y))) h).trans
        (mirror_op c (integrate y) _)

lemma physical_clock (c : Channel n m) :
    Grounded (PorePath.path n) (outlets c) (fun _ => 1) (pull c (clock c)) := by
  have h := physical_solution c (weight c)
  have he : lift c (weight c) = fun _ => 1 :=
    funext fun _ => div_self (weight_pos _ _).ne'
  rwa [he,integrate_weight] at h

lemma physical_load (c : Channel n m) (y : Row m) :
    Grounded (PorePath.path n) (outlets c) (fun i => 1+lift c y i)
      (pull c (integrate (load c y))) := by
  have h := physical_solution c (load c y)
  rwa [lift_load] at h

lemma fold_load (c : Channel n m) (x : Row n) :
    fold c (fun i => 1+x i) = load c (fold c x) := by
  funext i
  unfold load fold
  ring

lemma actual_mean {x X : Row n}
    (h : Grounded (PorePath.path n) (outlets c) (fun i => 1+x i) X) :
    avg X = requested c (pair (clock c) (fold c x)) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast n_pos c
  have hu := ports_pos c
  rw [average (PorePath.connected n) (physical_clock c) h,pull_pair,fold_load,Fintype.card_fin]
  have hh : pair (clock c) (load c (fold c x)) =
      pair (clock c) (weight c) + pair (clock c) (fold c x) := by
    simp [pair,load,mul_add,sum_add_distrib]
  rw [hh,requested,order]
  field_simp

/- VII. The cost of breaking the reflection symmetry. -/
variable {x X U : Row n}

lemma signed_projection (c : Channel n m) (x : Row n) (y : Row m) :
    signed (pull c (clock c)) (fun i => 1+x i) (pull c y) =
      c.ports * pair (product c (load c (fold c x))) y := by
  have he := pull_pair c (product c y) (fun i => 1+x i)
  rw [fold_load] at he
  calc
    _ = pair (pull c (product c y)) (fun i => 1+x i) := by
      exact sum_congr rfl fun i _ => by unfold pull product; ring
    _ = _ := by
      rw [he]
      exact congrArg ((c.ports:ℝ)*·) (sum_congr rfl fun i _ => by unfold product; ring)

lemma orthogonal {z : Row n}
    (h : Grounded (PorePath.path n) (outlets c) (fun i => x i-lift c (fold c x) i) z)
    (y : Row m) : pair (lift c y) z = 0 := by
  rw [PoreCriterion.pair_comm,swap (PorePath.connected n) h (physical_solution c y),
    pair_diff,pull_pair,pull_pair,fold_lift,sub_self]

lemma cost_split (h : Grounded (PorePath.path n) (outlets c) (fun i => 1+x i) X) :
    signed (pull c (clock c)) (fun i => 1+x i) X = c.ports * cost c (fold c x) +
      signed (pull c (clock c)) (fun i => x i - lift c (fold c x) i)
        (fun i => X i - pull c (integrate (load c (fold c x))) i) := by
  let y := fold c x
  let Y := pull c (integrate (load c y))
  let z := fun i => X i - Y i
  have hz := diff_grounded (physical_load c y) h
  have ho : pair (lift c (product c (load c y))) z = 0 :=
    orthogonal hz (product c (load c y))
  have he : lift c (product c (load c y)) = fun i => pull c (clock c) i * (1+lift c y i) := by
    funext i
    rw [lift,product,mul_div_assoc]
    change _ * lift c (load c y) i = _
    rw [lift_load]
    rfl
  rw [he] at ho
  have hm : signed (pull c (clock c)) (fun i => 1+x i) Y =
      c.ports * cost c y := signed_projection c x _
  change _ = c.ports * cost c y + _
  rw [← hm,← add_zero (signed _ _ Y),← ho]
  unfold signed pair
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  change _ = _ + _ * (X i - Y i)
  unfold z
  unfold Y y
  ring

lemma physical_mean {c : Channel n m} {x X U : Row n}
    (h : Passage (PorePath.path n) (outlets c) β x X U) :
    avg X = requested c (pair (clock c) (fold c x)) := actual_mean h.1

lemma actual_variance {c : Channel n m} {x X U : Row n}
    (h : Passage (PorePath.path n) (outlets c) β x X U) :
    let z := fun v => X v - pull c (integrate (load c (fold c x))) v
    scatter X U = lowerValue c β (pair (clock c) (fold c x)) (fold c x) +
      penalty (PorePath.path n) (pull c (clock c)) z ∧
      0 ≤ penalty (PorePath.path n) (pull c (clock c)) z ∧
      (penalty (PorePath.path n) (pull c (clock c)) z = 0 ↔ balanced c x) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast n_pos c
  have hu := ports_pos c
  let : Nonempty (Fin n) := ⟨⟨0,n_pos c⟩⟩
  have hy := physical_load c (fold c x)
  have hz := diff_grounded hy h.1
  have ht := physical_clock c
  have hc := PorePath.connected n
  intro z
  have hp := sign hc (sinks c) ht hz
  refine ⟨?_,hp.1,by simpa only [balanced,sub_eq_zero] using hp.2⟩
  have he : avg z = 0 := by
    unfold z
    rw [avg_sub,actual_mean hy,fold_lift,physical_mean h,sub_self]
  have hv := penalty_id hc ht hz
  change penalty _ _ z = _ - avg z ^ 2 at hv
  rw [he,Fintype.card_fin] at hv
  rw [scatter,physical_mean h,second hc ht h,cost_split h.1,pull_pair,Fintype.card_fin,hv,
    lowerValue,order]
  field_simp
  ring

/- VIII. Transport of the mean slice, the optimizer, and equality cases. -/

variable {lo : Fin m} {y : Row m}

lemma requested_injective (c : Channel n m) : Function.Injective (requested c) := by
  intro a b he
  exact add_left_cancel ((div_left_inj₀ (order_pos' c).ne').mp he)

lemma fold_fits (h : Fits c lo K B x) :
    Feasible (grid c lo) (K/c.ports) B (fold c x) := by
  obtain ⟨hm,ho,X,hX,hb⟩ := h
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro i
    exact div_nonneg (mul_nonneg (weight_pos c i).le (add_nonneg (hm.1 _) (hm.1 _))) (by norm_num)
  · rw [eq_div_iff (ports_pos c).ne',mul_comm,← fold_total,hm.2]
  · intro i hi
    change i < lo at hi
    simp [fold,ho (left c i) (by rwa [depth_left]),ho (right c i) (by rwa [depth_right])]
  · exact requested_injective c ((actual_mean hX).symm.trans hb)

lemma lift_fits (h : Feasible (grid c lo) (K/c.ports) B y) :
    Fits c lo K B (lift c y) := by
  refine ⟨⟨fun i => div_nonneg (h.1.1.1 _) (weight_pos _ _).le,?_⟩,?_,_,physical_load c y,?_⟩
  · rw [fold_total c,fold_lift,h.1.1.2]
    exact mul_div_cancel₀ _ (ports_pos c).ne'
  · intro i hi
    rw [lift,h.1.2 _ hi,zero_div]
  · rw [actual_mean (physical_load c y),fold_lift]
    exact congrArg (requested c) h.2

lemma lift_balanced (c : Channel n m) (y : Row m) : balanced c (lift c y) := by
  intro v _
  rw [fold_lift]

lemma lower_bound (h : Fits c lo K B x) (hx : Passage (PorePath.path n) (outlets c) β x X U) :
    lowerValue c β B (fold c x) ≤ scatter X U ∧
      (scatter X U = lowerValue c β B (fold c x) ↔ balanced c x) := by
  have hb : pair (clock c) (fold c x) = B := (fold_fits h).2
  obtain ⟨e,hp,he⟩ := actual_variance hx
  rw [hb] at e
  rw [e]
  exact ⟨le_add_of_nonneg_right hp,(add_eq_left).trans he⟩

lemma value_lift (h : Feasible (grid c lo) (K/c.ports) B y)
    (hy : Passage (PorePath.path n) (outlets c) β (lift c y) X U) :
    scatter X U = lowerValue c β B y := by
  have he := (lower_bound (lift_fits h) hy).2.mpr (lift_balanced c y)
  rwa [fold_lift] at he

lemma wins_iff (c : Channel n m) (lo : Fin m) (K B β : ℝ) (x : Row n) :
    Wins c lo β K B x ↔ Fits c lo K B x ∧ balanced c x ∧ Band (grid c lo) (fold c x) := by
  have hc := PorePath.connected n
  have he := sinks c
  have hv (u v : Row m) :
      lowerValue c β B u ≤ lowerValue c β B v ↔ cost c u ≤ cost c v := by
    unfold lowerValue
    rw [sub_le_sub_iff_right,div_le_div_iff_of_pos_right (order_pos' c),
      mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2),add_le_add_iff_right]
  rw [← show (Fits c lo K B x ∧ balanced c x ∧
      Best (grid c lo) (cost c) (K/c.ports) B (fold c x)) ↔
      (Fits c lo K B x ∧ balanced c x ∧ Band (grid c lo) (fold c x)) by
      rw [criterion (layer_law c lo)]
      exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.2⟩, fun h => ⟨h.1,h.2.1,fold_fits h.1,h.2.2⟩⟩]
  constructor
  · intro h
    obtain ⟨⟨X,U⟩,hx,_⟩ := exists_passage hc he β x
    have hl := lower_bound h.1 hx
    have ha (y : Row m) (hy : Feasible (grid c lo) (K/c.ports) B y) :
        scatter X U ≤ lowerValue c β B y := by
      obtain ⟨⟨Y,W⟩,hw,_⟩ := exists_passage hc he β (lift c y)
      exact (h.2 _ _ hx _ (lift_fits hy) Y W hw).trans_eq (value_lift hy hw)
    have hf := fold_fits h.1
    exact ⟨h.1,hl.2.mp (le_antisymm (ha _ hf) hl.1),hf,
      fun y hy => (hv _ _).mp (hl.1.trans (ha y hy))⟩
  · rintro ⟨hf,hb,ho⟩
    refine ⟨hf,?_⟩
    intro X U hx x' hf' Y W hy
    rw [(lower_bound hf hx).2.mpr hb]
    exact ((hv _ _).mpr (ho.2 _ (fold_fits hf'))).trans (lower_bound hf' hy).1

lemma lift_wins (h : Best (grid c lo) (cost c) (K/c.ports) B y) :
    Wins c lo β K B (lift c y) ∧ fold c (lift c y) = y := by
  rw [wins_iff,fold_lift]
  exact ⟨⟨lift_fits h.1,lift_balanced c y,necessary (layer_law c lo) h⟩,rfl⟩

lemma winners_equal {x' : Row n} (hx : Wins c lo β K B x) (hy : Wins c lo β K B x') :
    fold c x = fold c x' ∧ ∀ v, v ∉ outlets c → x v = x' v := by
  rw [wins_iff] at hx hy
  have hh := band_unique (layer_law c lo) (fold_fits hx.1) (fold_fits hy.1) hx.2.2 hy.2.2
  refine ⟨hh,?_⟩
  intro v hv
  rw [hx.2.1 v hv,hy.2.1 v hv,hh]

lemma explicit_physical (hK : 0 < K) (h : Wins c lo β K B x) :
    ∃ a b, lo ≤ a ∧ Block (fold c x) a b ∧ fold c x = formula (grid c lo) (K/c.ports) B a b := by
  rw [wins_iff] at h
  have hl := layer_law c lo
  have hm := (criterion hl _).mpr ⟨fold_fits h.1,h.2.2⟩
  obtain ⟨a,b,ha,hb,_,he⟩ := explicit_best hl (div_pos hK (ports_pos c)) hm
  exact ⟨a,b,ha,hb,he⟩

lemma layer_bounds {g : Grid m} (h : StrictMono g.T) (hi : i.val+1=m)
    (hy : Feasible g K B y) : g.T g.lo*K ≤ B ∧ B ≤ g.T i*K := by
  have hw := hy.1.1
  rw [← hy.2,← hw.2,mul_sum,mul_sum]
  constructor
  · apply sum_le_sum
    intro j _
    rcases lt_or_ge j g.lo with hj|hj
    · simp [hy.1.2 j hj]
    exact mul_le_mul_of_nonneg_right (h.monotone hj) (hw.1 j)
  · apply sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right (h.monotone (by omega : j ≤ i)) (hw.1 j)

lemma interpolate {g : Grid m} (h : StrictMono g.T) (hK : 0 < K)
    (hi : i.val+1=m) (hb : g.T g.lo*K ≤ B ∧ B ≤ g.T i*K) : ∃ y, Feasible g K B y := by
  by_cases he : g.lo = i
  · have e : g.T g.lo*K = B := le_antisymm hb.1 (by rw [he]; exact hb.2)
    rw [← e]
    exact ⟨_,atom_feasible hK le_rfl⟩
  have hlt : g.lo < i := by omega
  let D := g.T i - g.T g.lo
  have hd : 0 < D := sub_pos.mpr (h hlt)
  let z := (B - g.T g.lo * K)/D
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hb.1) hd.le
  have heq : z * (g.T i - g.T g.lo) = B - g.T g.lo*K :=
    div_mul_cancel₀ _ hd.ne'
  have hu : 0 ≤ K-z := sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by
    unfold D; linarith only [hb.2]))
  refine ⟨fun j => atom g.lo (K-z) j + atom i z j, ⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro j
    exact add_nonneg (ite_nonneg hu le_rfl) (ite_nonneg hz le_rfl)
  · rw [sum_add_distrib]
    simp [atom]
  · intro j hj
    simp [atom,hj.ne,(hj.trans hlt).ne]
  · simp only [pair,atom,mul_add,mul_ite,mul_zero,sum_add_distrib,Fintype.sum_ite_eq']
    linarith only [heq]

lemma ranges (c : Channel n m) (lo : Fin m) (K B β : ℝ) (hK : 0 < K)
    (i : Fin m) (hi : i.val+1=m) :
    let g := grid c lo
    let k := K/c.ports
    ((∃ x, Fits c lo K B x) ↔ g.T lo*k ≤ B ∧ B ≤ g.T i*k) ∧
      ((∃ x, Wins c lo β K B x) ↔ g.T lo*k ≤ B ∧ B ≤ g.T i*k) := by
  intro g k
  have h := layer_law c lo
  have hf : (∃ x, Fits c lo K B x) → g.T lo*k ≤ B ∧ B ≤ g.T i*k :=
    fun ⟨_,hx⟩ => layer_bounds h.inc hi (fold_fits hx)
  have hw : g.T lo*k ≤ B ∧ B ≤ g.T i*k → ∃ x, Wins c lo β K B x := by
    intro he
    obtain ⟨z,hz⟩ := attain h (interpolate h.inc (div_pos hK (ports_pos c)) hi he)
    exact ⟨_,(lift_wins hz).1⟩
  exact ⟨⟨hf, fun e => (hw e).imp fun _ v => v.1⟩,
    ⟨fun ⟨x,hx⟩ => hf ⟨x,hx.1⟩,hw⟩⟩

theorem solution : SurfacePathTarget := by
  refine ⟨grounded_curvature,?_⟩
  intro n m c lo g L E
  refine ⟨PorePath.connected n,sinks c,layer_law c lo,fun _ _ => threshold_decreases c lo,
    fun _ => threshold_close c lo,?_⟩
  intro K B β hK _ k
  exact ⟨fun _ _ _ h => ⟨physical_mean h, actual_variance h⟩, wins_iff c lo K B β,
    fun _ => lift_wins,fun _ _ => winners_equal,fun _ => explicit_physical hK,
    ranges c lo K B β hK⟩

end
end SurfacePath
