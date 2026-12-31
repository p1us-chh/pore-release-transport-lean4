module

public import PoreNesting.Target
import Mathlib.Tactic

@[expose] public section

namespace PoreNesting
noncomputable section
open TreeRelease PoreCriterion SimpleGraph Finset

variable {V : Type} [Fintype V] [Nonempty V]
  {c T : Weights V} {h x y u : Vec V} {s t K L β : ℝ} {i j : V}

local notation "N" => (Fintype.card V : ℝ)

/- The strictly convex allocation problem with an arbitrary fixed field. -/

def remainder (c T : Weights V) (x : Vec V) : ℝ :=
  scale T * energy c (act T x) + N * pair (act T x) (act T x)

omit [Nonempty V] in
lemma act_plus (T : Weights V) (x y : Vec V) (i : V) :
    act T (fun j => x j+y j) i = act T x i+act T y i := by
  simp only [act,pair,mul_add,sum_add_distrib]

omit [Nonempty V] in
lemma act_mul (T : Weights V) (x : Vec V) (a : ℝ) (i : V) :
    act T (fun j => a*x j) i = a*act T x i := by
  unfold act pair
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [Nonempty V] in
lemma op_plus (T : Weights V) (x y : Vec V) (i : V) :
    operator T (fun j => x j+y j) i = operator T x i + operator T y i := by
  simp only [operator,funext (act_plus T x y),act_plus]
  ring

omit [Nonempty V] in
lemma op_mul (T : Weights V) (x : Vec V) (a : ℝ) (i : V) :
    operator T (fun j => a*x j) i = a*operator T x i := by
  simp only [operator,funext (act_mul T x a),act_mul]
  ring

omit [Nonempty V] in
lemma remainder_mul (c T : Weights V) (x : Vec V) (a : ℝ) :
    remainder c T (fun j => a*x j) = a^2 * remainder c T x := by
  have he : act T (fun j => a*x j) = fun i => a*act T x i := funext (act_mul T x a)
  unfold remainder energy pair
  rw [he]
  simp only [lap_scale,mul_sum]
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [Nonempty V] in
lemma field_pair (T : Weights V) (h x y : Vec V) :
    pair (field T h x) y = pair h y + 2*scale T*pair (act T x) y +
      2*N*pair (act T (act T x)) y := by
  simp only [field,operator,pair,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  ring

lemma delta (hc : Network c) (ht : Response c (fun _ => 1) T)
    (h x y : Vec V) :
    cost T h y - cost T h x = pair (field T h x) (fun i => y i-x i) +
      remainder c T (fun i => y i-x i) := by
  rw [field_pair,remainder,centered_energy hc ht,act_sub]
  unfold cost
  simp only [pair_diff,pair_diff_left]
  rw [← act_adjoint hc ht (act T x) y,← act_adjoint hc ht (act T x) x,
    PoreCriterion.pair_comm (act T x) (act T y),PoreCriterion.pair_comm (act T x) x,PoreCriterion.pair_comm (act T x) y,
    act_adjoint hc ht y x,PoreCriterion.pair_comm (act T y) x]
  ring

lemma strong (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hx : Mass x s) (hy : Mass y s) (hne : x ≠ y) :
    0 < remainder c T (fun i => y i-x i) := by
  have hu (i : V) : lap c (act T (fun j => y j-x j)) i = y i-x i := by
    rw [act_lap hc ht,sum_sub_distrib,hy.2,hx.2,sub_self,zero_div,sub_zero]
  have hp := positive_curve hc ht hu hne
  exact pos_of_mul_pos_right hp (by positivity)

lemma best_iff (hc : Network c) (ht : Response c (fun _ => 1) T)
    (h : Vec V) (s : ℝ) (x : Vec V) :
    Best T h s x ↔ Mass x s ∧ supportTest x (field T h x) := by
  constructor
  · rintro ⟨hx,hm⟩
    refine ⟨hx,(exchange hx _).mpr ?_⟩
    intro y hy
    by_contra! hn
    have hne : x ≠ y := by
      intro e
      subst y
      simp [pair] at hn
    let z := fun i => y i-x i
    let p := pair (field T h x) z
    let q := remainder c T z
    have hp : 0 < -p := neg_pos.mpr hn
    have hq : 0 < q := strong hc ht hx hy hne
    obtain ⟨a,ha,ha'⟩ := exists_between (lt_min zero_lt_one (div_pos hp hq))
    obtain ⟨ha1,hb⟩ := lt_min_iff.mp ha'
    have hg := hm _ (blend_mass hx hy ha ha1)
    have he := delta hc ht h x (blend a x y)
    have hz : (fun i => blend a x y i - x i) = fun i => a*z i := by
      funext i
      unfold blend z
      ring
    have hj : pair (field T h x) (fun i => a*z i) = a*p := by
      unfold p pair
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [hz,remainder_mul,hj] at he
    have hbad : a*(p+a*q) < 0 :=
      mul_neg_of_pos_of_neg ha (by linarith only [(lt_div_iff₀ hq).mp hb])
    unfold q at hbad
    linarith only [he,hg,hbad]
  · rintro ⟨hx,hs⟩
    refine ⟨hx,?_⟩
    intro y hy
    by_cases hn : x=y
    · rw [hn]
    rw [← sub_nonneg,delta hc ht]
    exact add_nonneg ((exchange hx _).mp hs y hy) (strong hc ht hx hy hn).le

lemma unique (hc : Network c) (ht : Response c (fun _ => 1) T)
    (h : Vec V) (s : ℝ) (hs : 0 < s) : ∃! x, Best T h s x := by
  have he : {x : Vec V | Mass x s}.Nonempty := ⟨uniform V s,uniform_mass V hs⟩
  have hcont : Continuous (cost T h) := by
    unfold cost pair act pair
    fun_prop
  obtain ⟨x,hx,hm⟩ := (mass_compact V s).exists_isMinOn he hcont.continuousOn
  have hb : Best T h s x := ⟨hx,fun _ hy => hm hy⟩
  refine ⟨x,hb,?_⟩
  intro y hy
  by_contra hn
  have h1 := (exchange hb.1 _).mp ((best_iff hc ht h s x).mp hb).2 y hy.1
  have h2 := strong hc ht hb.1 hy.1 (Ne.symm hn)
  have h3 := hy.2 _ hb.1
  linarith only [h1,h2,h3,delta hc ht h x y]

/- Returning to physical capacity rescales both the field and the mass. -/

lemma factor_pos (V : Type) [Fintype V] [Nonempty V] {K : ℝ} (hk : 0 < K) :
    0 < 1 + K/Fintype.card V := add_pos zero_lt_one (div_pos hk (order_pos V))

lemma norm_mass (hk : 0 < K) (hx : Mass x K) : Mass (normalize K x) (stage V K) := by
  refine ⟨fun i => div_nonneg (hx.1 i) (factor_pos V hk).le,?_⟩
  simp only [normalize,stage,← sum_div,hx.2]

lemma norm_price (T : Weights V) (hk : 0 < K) (x : Vec V) (i : V) :
    price T K x i = (1+K/N)*field T (score T) (normalize K x) i := by
  have he : normalize K x = fun j => (1/(1+K/N))*x j := by
    funext j
    simp [normalize,div_eq_mul_inv,mul_comm]
  rw [he,field,op_mul]
  unfold price operator
  field_simp [(factor_pos V hk).ne']
  ring

lemma normalized (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hb : 0 < β) (hk : 0 < K) (hx : Mass x K) :
    Minimizes c β K x ↔ Best T (score T) (stage V K) (normalize K x) := by
  rw [exact_support hc ht hb hk hx,best_iff hc ht,and_iff_right (norm_mass hk hx)]
  have hw := factor_pos V hk
  constructor
  · intro hm i j hi
    have hx' : 0 < x i := (div_pos_iff_of_pos_right hw).mp hi
    exact le_of_mul_le_mul_left (by rw [← norm_price T hk x,← norm_price T hk x]; exact hm i j hx') hw
  · intro hm i j hi
    rw [norm_price T hk,norm_price T hk]
    exact mul_le_mul_of_nonneg_left (hm i j (div_pos hi hw)) hw.le

lemma progressive (hc : Network c) (ht : Response c (fun _ => 1) T)
    (ha : Increasing T) : Progressive c := by
  intro β K L hb hk hkl x y hx hy i
  have hl := hk.trans hkl
  have hw := factor_pos V hk
  have hw' := factor_pos V hl
  have hm : stage V K < stage V L := by
    apply (div_lt_div_iff₀ hw hw').mpr
    linarith only [hkl,show K*(L/N) = L*(K/N) by ring]
  have hz := ha (score T) _ _ (div_pos hk hw) hm _ _
    ((normalized hc ht hb hk hx.1).mp hx) ((normalized hc ht hb hl hy.1).mp hy) i
  refine ⟨hz,?_⟩
  intro hi
  have h0 := (div_le_div_iff₀ hw hw').mp hz
  have h1 := mul_lt_mul_of_pos_left
    (add_lt_add_right (div_lt_div_of_pos_right hkl (order_pos V)) 1) hi
  apply lt_of_mul_lt_mul_right _ hw.le
  linarith only [h0,h1]

/- An increment is optimized in the current marginal field. The maximum
principle preserves the old minimizers of that field, including ties. -/

lemma increasing_of_maximum (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hm : Maximum T) : Increasing T := by
  intro h s t hs hst x y hx hy
  have hz := ((best_iff hc ht _ _ _).mp hx).2
  have hp := sub_pos.mpr hst
  obtain ⟨u,hu⟩ := (unique hc ht (field T h x) (t-s) hp).exists
  have hw := ((best_iff hc ht _ _ _).mp hu).2
  let z : Vec V := fun i => x i + u i
  have he (i) : field T h z i = field T (field T h x) u i := by
    unfold field z
    rw [op_plus]
    ring
  have hbest : Best T h t z := by
    apply (best_iff hc ht _ _ _).mpr
    refine ⟨⟨fun i => add_nonneg (hx.1.1 i) (hu.1.1 i),?_⟩,?_⟩
    · simp only [z,sum_add_distrib,hx.1.2,hu.1.2]
      ring
    · intro i j hi
      rw [he,he]
      by_cases hui : 0 < u i
      · exact hw i j hui
      have hxi : 0 < x i := by unfold z at hi; linarith
      obtain ⟨k,hk,hk'⟩ := hm u _ hu.1 hp i
      exact (add_le_add (hz i k hxi) hk').trans (hw k j hk)
  have eq := (unique hc ht h t (hs.trans hst)).unique hbest hy
  intro i
  rw [← eq]
  exact le_add_of_nonneg_right (hu.1.1 i)

omit [Nonempty V] in
lemma nested_of_increasing (ha : Increasing T) : Nested T := by
  intro h s t hs hst x y hx hy i hi
  exact hi.trans_le (ha h s t hs hst x y hx hy i)

/- Failure of the maximum principle prescribes a field that evicts a site. -/

section Spot
variable [DecidableEq V]

omit [Nonempty V] in
lemma spot_mass (i : V) (hs : 0 < s) : Mass (spot i s) s := by
  refine ⟨fun j => ?_,?_⟩
  · unfold spot
    split <;> linarith
  simp [spot]

omit [Fintype V] [Nonempty V] in
lemma spot_self (i : V) (s : ℝ) : spot i s i = s := by simp [spot]

omit [Nonempty V] in
lemma spot_op (T : Weights V) (s : ℝ) (i j : V) :
    operator T (spot i s) j = s*operator T (spot i 1) j := by
  rw [← op_mul]
  have he : spot i s = fun k => s*spot i 1 k := by
    funext k
    simp [spot,mul_ite]
  rw [he]

omit [Nonempty V] in
lemma spot_pair (h : Vec V) (i : V) : pair h (spot i 1) = h i := by
  simp [pair,spot,mul_ite]

lemma small_spot (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hm : 0 < t) (hh : ∀ j, j ≠ i → h i < h j) :
    ∃ s, 0 < s ∧ s < t ∧ Best T h s (spot i s) := by
  let d := fun j => operator T (spot i 1) i - operator T (spot i 1) j
  let f := fun j => if j=i then t else (h j-h i)/(|d j|+1)
  have hf (j) : 0 < f j := by
    unfold f
    split
    · exact hm
    next hn => exact div_pos (sub_pos.mpr (hh j hn)) (by positivity)
  obtain ⟨k,_,hk⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨s,hs,hb⟩ := exists_between (lt_min hm (hf k))
  obtain ⟨hs',hs''⟩ := lt_min_iff.mp hb
  refine ⟨s,hs,hs',(best_iff hc ht _ _ _).mpr ⟨spot_mass i hs,?_⟩⟩
  intro a b ha
  have he : a = i := by by_contra hn; simp [spot,hn] at ha
  subst a
  by_cases hbi : b=i
  · rw [hbi]
  have hu := hs''.trans_le (hk b (mem_univ _))
  rw [show f b = _ from ite_eq_right hbi] at hu
  have hu' := (lt_div_iff₀ (by positivity : 0 < |d b|+1)).mp hu
  have hd := mul_le_mul_of_nonneg_left (le_abs_self (d b)) hs.le
  rw [field,field,spot_op T s,spot_op T s]
  unfold d at hd hu'
  linarith only [hd,hu',hs]

lemma evict (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hu : Mass u t) (hm : 0 < t)
    (hf : ∀ j, 0 < u j → operator T u j < operator T u i) :
    ∃ h s, 0 < s ∧ s < t ∧ Best T h s (spot i s) ∧ Best T h t u := by
  let p := operator T u
  let h := fun j => if j=i ∨ 0 < u j then -p j else 1+|p i|+|p j|
  have h1 (j) (hj : j ≠ i) : h i < h j := by
    have hi : h i = -p i := by simp [h]
    rw [hi]
    unfold h
    split
    next hy => exact neg_lt_neg (hf j (hy.resolve_left hj))
    linarith only [neg_le_abs (p i),abs_nonneg (p j)]
  obtain ⟨s,hs,ht',hx⟩ := small_spot hc ht hm h1
  refine ⟨h,s,hs,ht',hx,(best_iff hc ht _ _ _).mpr ⟨hu,?_⟩⟩
  intro a b ha
  change h a + p a ≤ h b + p b
  rw [show h a = -p a from ite_eq_left (Or.inr ha),neg_add_cancel]
  unfold h
  split
  · rw [neg_add_cancel]
  linarith only [neg_le_abs (p b),abs_nonneg (p i)]

lemma maximum_of_nested (hc : Network c) (ht : Response c (fun _ => 1) T)
    (ha : Nested T) : Maximum T := by
  intro u m hu hm i
  by_contra! hf
  obtain ⟨h,s,hs,hs',hx,hy⟩ := evict hc ht hu hm hf
  have hi := ha h s m hs hs' _ _ hx hy i (by rw [spot_self]; exact hs)
  exact lt_irrefl _ (hf i hi)

lemma switch_of_gap (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hd : operator T (spot j 1) j < operator T (spot j 1) i) :
    Switch T i j := by
  apply evict hc ht (spot_mass j zero_lt_one) zero_lt_one
  intro k hk
  have h : k = j := by by_contra hn; simp [spot,hn] at hk
  exact h ▸ hd

lemma strict_switch (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hne : i ≠ j) :
    0 < operator T (spot i 1) i - operator T (spot i 1) j +
      (operator T (spot j 1) j - operator T (spot j 1) i) := by
  let x := spot i 1
  let y := spot j 1
  have hn : x ≠ y := by
    intro he
    have hi := congrFun he i
    simp [x,y,spot,hne] at hi
  have hx : Mass x 1 := spot_mass i zero_lt_one
  have hy : Mass y 1 := spot_mass j zero_lt_one
  have h1 := strong hc ht hx hy hn
  have h2 := strong hc ht hy hx hn.symm
  have hd := delta hc ht (fun _ => 0) x y
  have he := delta hc ht (fun _ => 0) y x
  unfold x y at *
  rw [pair_diff,spot_pair,spot_pair] at hd he
  simp only [field,zero_add] at hd he
  linarith only [h1,h2,hd,he]

lemma switch_iff (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hne : i ≠ j) :
    Switch T i j ↔ operator T (spot j 1) j < operator T (spot j 1) i := by
  refine ⟨?_,switch_of_gap hc ht⟩
  rintro ⟨h,s,hs,hs',hx,hy⟩
  have h1 := ((best_iff hc ht _ _ _).mp hx).2 i j (by rw [spot_self]; exact hs)
  have h2 := ((best_iff hc ht _ _ _).mp hy).2 j i (by rw [spot_self]; exact zero_lt_one)
  unfold field at h1 h2
  rw [spot_op T s,spot_op T s] at h1
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hs'.le)
  linarith only [h1,h2,mul_pos hs (strict_switch hc ht hne)]

end Spot

/- A Green-entry test implies the maximum principle. -/

lemma op_lap (hc : Network c) (ht : Response c (fun _ => 1) T) (u : Vec V) (i : V) :
    lap c (operator T u) i =
    2*scale T*(u i - (∑ j, u j)/N) + 2*N*act T u i := by
  unfold operator
  rw [lap_add,lap_scale,lap_scale,act_lap hc ht,act_lap hc ht,act_zero hc ht,
    zero_div,sub_zero]

lemma op_outside (hc : Network c) (ht : Response c (fun _ => 1) T)
    (h0 : Screen T) (hu : Mass u t) (hi : u i = 0) :
    lap c (operator T u) i ≤ 0 := by
  have he : N^2 * act T u i ≤ scale T*t := by
    unfold act pair
    rw [← hu.2,mul_sum,mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hij : i=j
    · rw [← hij,hi,mul_zero,mul_zero,mul_zero]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h0 i j hij) (hu.1 j)
  have hx : N * lap c (operator T u) i = 2*(N^2 * act T u i - scale T*t) := by
    rw [op_lap hc ht,hi,hu.2]
    field_simp [(order_pos V).ne']
    ring
  exact nonpos_of_mul_nonpos_right (by rw [hx]; linarith only [he]) (order_pos V)

omit [Nonempty V] in
lemma positive_site (hu : Mass u t) (ht : 0 < t) : ∃ j, 0 < u j := by
  by_contra! hn
  have he : (∑ j, u j) ≤ 0 := sum_nonpos fun j _ => hn j
  exact ht.not_ge (hu.2 ▸ he)

lemma maximum_of_screen (hc : Network c) (ht : Response c (fun _ => 1) T)
    (h0 : Screen T) : Maximum T := by
  classical
  intro u t hu hp i
  by_contra! hf
  let p := operator T u
  obtain ⟨v,_,hv⟩ := exists_max_image univ p univ_nonempty
  let a := univ.filter fun w => p w = p v
  have ha (w) : w ∈ a ↔ p w = p v := by simp [a]
  have he (w) (hw : w ∈ a) : u w = 0 := by
    refine le_antisymm ?_ (hu.1 w)
    by_contra! hw'
    exact (hf w hw').not_ge ((hv i (mem_univ _)).trans ((ha w).mp hw).ge)
  have hx : a ≠ univ := by
    obtain ⟨w,hw⟩ := positive_site hu hp
    intro h'
    exact hw.ne' (he w (h' ▸ mem_univ _))
  obtain ⟨j,hj,k,hk,he'⟩ := hc.2.2 a ⟨v,(ha v).mpr rfl⟩ hx
  have hl (w) : p w ≤ p j := (hv w (mem_univ _)).trans ((ha j).mp hj).ge
  have hk' : p k < p j := lt_of_le_of_ne (hl k)
    (fun hy => hk ((ha k).mpr (hy.trans ((ha j).mp hj))))
  have hg : 0 < lap c p j := sum_pos'
    (fun w _ => mul_nonneg (hc.1 j w) (sub_nonneg.mpr (hl w)))
    ⟨k,mem_univ _,mul_pos he' (sub_pos.mpr hk')⟩
  exact hg.not_ge (op_outside hc ht h0 hu (he j hj))

/- Up to order four the test follows from positivity and centering. -/

lemma green_pair_nn (hc : Network c) (ht : Response c (fun _ => 1) T)
    (i j : V) (d : ℝ) :
    0 ≤ green T i i + 2*d*green T i j + d^2*green T j j := by
  classical
  let z := fun k => spot i 1 k + d*spot j 1 k
  have he (k) : act T z k = green T k i + d*green T k j := by
    unfold z
    rw [act_plus,act_mul,act,act,spot_pair,spot_pair]
  have hh := energy_nn hc (act T z)
  rw [centered_energy hc ht,PoreCriterion.pair_comm] at hh
  have hz : pair (act T z) z = pair (act T z) (spot i 1) + d * pair (act T z) (spot j 1) := by
    unfold z pair
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hz,spot_pair,spot_pair,he,he,green_symm hc ht j i] at hh
  linarith only [hh]

lemma diag_sum (ht : Response c (fun _ => 1) T) :
    N * (∑ k, green T k k) = scale T := by
  rw [mul_sum,scale]
  refine sum_congr rfl fun i _ => ?_
  rw [green,(ht i).1 _ (mem_singleton_self _),sub_zero,mul_div_cancel₀ _ (order_pos V).ne']

lemma small_screen (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hn : Fintype.card V ≤ 4) : Screen T := by
  classical
  intro i j hij
  by_cases hn0 : green T i j ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn0).trans (scale_nn hc ht)
  have hp : 0 < green T i j := lt_of_not_ge hn0
  have hn4 : N ≤ 4 := by exact_mod_cast hn
  have hd : 2 * green T i j ≤ green T i i + green T j j := by
    linarith only [green_pair_nn hc ht i j (-1)]
  let f := fun k => (green T i i + green T j j) + 2*green T k k +
    2*green T i k + 2*green T j k
  have hf (k : V) : 0 ≤ f k := by
    unfold f
    linarith only [green_pair_nn hc ht i k 1,green_pair_nn hc ht j k 1]
  have he : (∑ k ∈ ({i,j}:Finset V), f k) ≤ ∑ k, f k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hf k
  rw [sum_pair hij] at he
  have hz : (∑ k, f k) = N*(green T i i+green T j j)+2*∑ k, green T k k := by
    unfold f
    simp only [sum_add_distrib,const_sum,← mul_sum,green_zero,mul_zero,add_zero,mul_add]
  rw [hz] at he
  unfold f at he
  rw [green_symm hc ht j i] at he
  have hsum : N*green T i j ≤ ∑ k, green T k k := by
    have h1 := mul_le_mul_of_nonneg_right hn4 hp.le
    have h2 := mul_le_mul_of_nonneg_right hn4
      (show 0 ≤ green T i i+green T j j by linarith only [hd,hp])
    linarith only [he,h1,h2,hd]
  rw [← diag_sum ht,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (order_pos V).le

theorem general : General := by
  intro V _ _ _ c hc T ht
  have hn : Nested T ↔ Maximum T :=
    ⟨maximum_of_nested hc ht,fun hm => nested_of_increasing (increasing_of_maximum hc ht hm)⟩
  exact ⟨unique hc ht,best_iff hc ht,fun _ _ hb hk _ => normalized hc ht hb hk,hn,
    ⟨nested_of_increasing,fun hx => increasing_of_maximum hc ht (hn.mp hx)⟩,
    fun hs => increasing_of_maximum hc ht (maximum_of_screen hc ht hs),
    small_screen hc ht,progressive hc ht,fun _ _ => switch_iff hc ht⟩

/- On a unit tree, a largest off-diagonal Green entry occurs on a leaf
edge. The transmission comparison identifies the outward end. -/

variable [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma green_edge (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (he : G.Adj i j) :
    2*N^2*green T i j =
      N*(transmission G i + transmission G j - N) - 2*wiener G := by
  have hf (a b) : N^2*green T a b = N*(readAt T a-T a b) := by
    rw [green,sq,mul_assoc,mul_div_cancel₀ _ (order_pos V).ne']
  have hh := hf j i
  rw [green_symm (network h.connected) ht j i] at hh
  have hd := commute h ht i j
  rw [dist_eq_one_iff_adj.mpr he,Nat.cast_one,mul_one] at hd
  linarith only [hh,hf i j,read_wiener h ht i,read_wiener h ht j,
    congrArg (fun a => N*a) hd]

lemma leaf_entry (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (he : LeafEdge G i j) :
    N^2*green T i j = N*(transmission G i-(N-1)) - wiener G := by
  obtain ⟨q⟩ := rooted h.connected j
  have hd := q.trans_step h ht he.2.ne
  rw [q.center_step h.connected he.2,(q.one_iff_leaf h ht he.2.ne).mpr he.1] at hd
  linarith only [green_edge h ht he.2,congrArg (fun a => N*a) hd]

lemma adjacent_max (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hne : i ≠ j) (hm : ∀ u v, u ≠ v → green T u v ≤ green T i j) : G.Adj i j := by
  by_contra hbad
  have hl : 0 ≤ lap (rates G) (green T i) j := by
    apply sum_nonneg
    intro u _
    by_cases hu : i=u
    · subst u
      simp [rates,show ¬G.Adj j i from fun he => hbad he.symm]
    exact mul_nonneg ((network h.connected).1 _ _) (sub_nonneg.mpr (hm _ _ hu))
  rw [green_lap (network h.connected) ht,ite_eq_right hne.symm,zero_sub] at hl
  exact (neg_neg_of_pos (one_div_pos.mpr (order_pos V))).not_ge hl

lemma terminal_max (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (he : G.Adj i j) (ho : transmission G j ≤ transmission G i)
    (hm : ∀ u v, u ≠ v → green T u v ≤ green T i j) : G.degree i = 1 := by
  obtain ⟨q⟩ := rooted h.connected j
  apply (q.leaf_iff h he.ne).mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨hne,hp⟩ := q.mem_sons.mp hk
  have hed := q.edge k hne
  rw [hp] at hed
  have hx := q.trans_step h ht he.ne
  rw [q.center_step h.connected he] at hx
  have hy := q.trans_step h ht hne
  rw [hp] at hy
  have hh : transmission G j < transmission G k := by
    linarith only [ho,hx,hy,q.size_child h ht hk]
  have h0 := order_pos V
  have hw := mul_le_mul_of_nonneg_left (hm _ _ hed.ne) (show 0 ≤ 2*N^2 by positivity)
  rw [green_edge h ht hed,green_edge h ht he] at hw
  linarith only [hw,mul_lt_mul_of_pos_left hh h0]

lemma screen_iff (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T) :
    Screen T ↔ LeafTest G := by
  constructor
  · intro hs i hi
    obtain ⟨j,hj,_⟩ := degree_eq_one_iff_existsUnique_adj.mp hi
    have hx := hs i j hj.ne
    rw [leaf_entry h ht (show LeafEdge G i j from ⟨hi,hj⟩),scale_wiener h ht] at hx
    linarith only [hx]
  · intro hl a b hab
    let s := univ.filter (fun p : V × V => p.1 ≠ p.2)
    obtain ⟨⟨i,j⟩,hp,hm⟩ := exists_max_image s (fun p => green T p.1 p.2)
      ⟨(a,b),mem_filter.mpr ⟨mem_univ _,hab⟩⟩
    have hmax (u v) (hu : u ≠ v) : green T u v ≤ green T i j :=
      hm (u,v) (mem_filter.mpr ⟨mem_univ _,hu⟩)
    have hed := adjacent_max h ht ((mem_filter.mp hp).2 : i ≠ j) hmax
    have hb {u v} (he : G.Adj u v) (ho : transmission G v ≤ transmission G u)
        (heq : green T u v = green T i j) :
        N^2*green T i j ≤ scale T := by
      have hs := terminal_max h ht he ho
        (fun c d hne => (hmax c d hne).trans heq.ge)
      rw [← heq,leaf_entry h ht (show LeafEdge G u v from ⟨hs,he⟩),scale_wiener h ht]
      linarith only [hl u hs]
    apply (mul_le_mul_of_nonneg_left (hmax a b hab) (sq_nonneg N)).trans
    rcases le_total (transmission G i) (transmission G j) with h1|h1
    · exact hb hed.symm h1 (green_symm (network h.connected) ht _ _)
    exact hb hed h1 rfl

lemma leaf_switch (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (he : LeafEdge G i j) :
    Switch T i j ↔ 2*wiener G < N * (transmission G i - (N-1)) := by
  have hc := network h.connected
  rw [switch_iff hc ht he.2.ne]
  have hh := op_lap hc ht (spot j 1) i
  rw [leaf_lap he,(spot_mass j zero_lt_one).2,act,spot_pair,
    show spot j 1 i = 0 by simp [spot,he.2.ne],scale_wiener h ht] at hh
  have hx : N*(operator T (spot j 1) i - operator T (spot j 1) j) =
      2*(N*(transmission G i - (N-1)) - 2*wiener G) := by
    have hy : N*(operator T (spot j 1) i - operator T (spot j 1) j) =
        2*(N^2*green T i j - wiener G) := by
      rw [hh]
      field_simp [(order_pos V).ne']
      ring
    rw [hy,leaf_entry h ht he]
    ring
  rw [← sub_pos,← mul_pos_iff_of_pos_left (order_pos V),hx,mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<2),
    sub_pos]

lemma nested_iff (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T) :
    Nested T ↔ LeafTest G := by
  have hc := network h.connected
  constructor
  · intro hn i hi
    by_contra! hh
    obtain ⟨j,hj,_⟩ := degree_eq_one_iff_existsUnique_adj.mp hi
    obtain ⟨f,s,hs,hs1,hx,hy⟩ := (leaf_switch h ht (show LeafEdge G i j from ⟨hi,hj⟩)).mpr hh
    have he := hn f s 1 hs hs1 _ _ hx hy i (by rw [spot_self]; exact hs)
    simp [spot,hj.ne] at he
  intro hl
  exact nested_of_increasing (increasing_of_maximum hc ht
    (maximum_of_screen hc ht ((screen_iff h ht).mpr hl)))

/- Order seven is the last universally safe order on unit trees. -/

lemma front_small {n : ℕ} (hl : 3 ≤ n) (hu : n ≤ 7) :
    0 < TreeBroom.front n 2 + (n:ℝ)*(n-1) := by
  interval_cases n <;> norm_num [TreeBroom.front,Fin.sum_univ_succ]

lemma small_tree (h : G.IsTree) (hl : 3 ≤ Fintype.card V)
    (hu : Fintype.card V ≤ 7) : LeafTest G := by
  intro i _
  obtain ⟨a,hp⟩ := TreeBroom.sorted_profile h rfl i
  have he := (TreeBroom.support h rfl hl hp 2 (by norm_num)).1
  linarith only [front_small hl hu,he]

theorem tree : TreeTest := by
  intro V _ _ _ G _ h hl
  refine ⟨small_tree h hl,?_⟩
  intro T ht
  have hc := network h.connected
  exact ⟨screen_iff h ht,nested_iff h ht,
    fun ha => progressive hc ht (increasing_of_maximum hc ht
      (maximum_of_screen hc ht ((screen_iff h ht).mpr ha))),fun _ _ => leaf_switch h ht⟩

/- A four-edge handle supplies a violating site at every larger order. -/

lemma witness_gap {n : ℕ} (hn : 8 ≤ n) :
    2*TreeBroom.indexValue n 5 0 < (n:ℝ)*(TreeBroom.depthSum n 5 0 - ((n:ℝ)-1)) := by
  let f := fun j : ℕ => ((n:ℝ)-1-j)*(2*((j:ℝ)-1)-n)
  have hsum (i : Fin n) : TreeBroom.penalty n 2 (TreeBroom.packed n 5 0 i) =
      if i.val < 5 then f i.val else 0 := by
    by_cases hi : i.val < 5
    · rw [ite_eq_left hi,
        show TreeBroom.packed n 5 0 i = TreeBroom.cap i from ite_eq_left hi,
        TreeBroom.penalty,TreeBroom.cap_cast]
      unfold f
      ring
    simp [TreeBroom.penalty,TreeBroom.packed,hi]
  have he := TreeBroom.weighted_sum (TreeBroom.packed n 5 0) 2
  change 2*TreeBroom.indexValue n 5 0 - n*TreeBroom.depthSum n 5 0 = _ at he
  have he' : (range n).filter (fun i => i<5) = range 5 := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp_rw [hsum] at he
  rw [Fin.sum_univ_eq_sum_range (fun j => if j<5 then f j else 0) n,← sum_filter,he'] at he
  norm_num [sum_range_succ,f] at he
  have hn' : 8 ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith only [he,hn',sq_nonneg ((n:ℝ)-8)]

theorem sharp : Sharp := by
  classical
  intro n hn
  have hl : 3 ≤ n := by omega
  have hv : TreeBroom.Valid n 5 0 := by unfold TreeBroom.Valid; omega
  obtain ⟨G,i,h,_,hh,hw,hne⟩ := (TreeBroom.realizations hl).2 5 0 hv
  let _ : Nonempty (Fin n) := ⟨i⟩
  have h1 := hne (by norm_num)
  have hd := degree_eq_one_iff_existsUnique_adj.mpr h1
  obtain ⟨j,hj,_⟩ := h1
  have he : LeafEdge G i j := ⟨hd,hj⟩
  have hbad : 2*wiener G < (Fintype.card (Fin n) : ℝ) *
      (transmission G i - (Fintype.card (Fin n) - 1 : ℝ)) := by
    rw [hh,hw,Fintype.card_fin]
    exact witness_gap hn
  have hneg : ¬ LeafTest G := fun ht => hbad.not_ge (ht i he.1)
  refine ⟨G,inferInstance,i,j,h,he,hneg,response_exists (network h.connected) _,?_⟩
  intro T ht
  exact ⟨fun hu => hneg ((nested_iff h ht).mp hu),(leaf_switch h ht he).mpr hbad⟩

theorem solution : PoreNestingTarget := ⟨general,tree,sharp⟩

end
end PoreNesting
