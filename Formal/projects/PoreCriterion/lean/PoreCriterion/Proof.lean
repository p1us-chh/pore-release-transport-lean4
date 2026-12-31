module

public import PoreCriterion.Target
import Mathlib.Tactic

@[expose] public section

namespace PoreCriterion
noncomputable section
/- Part I. Grounded equations and real extension of PoreNetwork. -/
open Finset

variable {V : Type} [Fintype V] {c : Weights V} {s : Finset V}
  {π ρ x t z : Vec V} {K ε : ℝ}

/- Grounded Dirichlet solver adapted from the companion OutletDesign project. -/
lemma lap_add (c : Weights V) (u v : Vec V) (i : V) :
    lap c (fun j => u j + v j) i = lap c u i + lap c v i := by
  unfold lap
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

lemma lap_sub (c : Weights V) (u v : Vec V) (i : V) :
    lap c (fun j => u j - v j) i = lap c u i - lap c v i := by
  unfold lap
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

lemma lap_total (hc : Network c) (u : Vec V) : ∑ i, lap c u i = 0 := by
  unfold lap
  have h : (∑ i, ∑ j, c i j * (u i - u j)) = -(∑ i, ∑ j, c i j * (u i - u j)) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hc.2.1 j i]
    ring
  linarith

lemma adjoint (hc : Network c) (u v : Vec V) :
    pair u (lap c v) = pair v (lap c u) := by
  have h : (∑ i, ∑ j, c i j * u i * v j) = ∑ i, ∑ j, c i j * v i * u j := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hc.2.1 j i]
    ring
  apply sub_eq_zero.mp
  rw [← sub_eq_zero.mpr h.symm]
  unfold pair lap
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- A negative minimum off the boundary would have a strictly lower neighbour. -/
lemma minimum_principle (hc : Network c) (hs : s.Nonempty)
    (u : Vec V) (hS : ∀ i ∈ s, u i = 0) (hi : ∀ i ∉ s, 0 ≤ lap c u i) :
    ∀ i, 0 ≤ u i := by
  classical
  intro i
  by_contra! hu
  obtain ⟨m, _, hm⟩ := exists_min_image (univ : Finset V) u ⟨i,mem_univ _⟩
  have hn : u m < 0 := lt_of_le_of_lt (hm i (mem_univ _)) hu
  let B := univ.filter fun j => u j = u m
  have hB : ∀ j, j ∈ B ↔ u j = u m := fun j => by simp [B]
  have hdis (j) (hj : j ∈ B) : j ∉ s := by
    intro hj'
    exact hn.ne' ((hS j hj').symm.trans ((hB j).mp hj))
  have hproper : B ≠ univ := by
    obtain ⟨p,hp⟩ := hs
    intro he
    exact hdis p (he.symm ▸ mem_univ p) hp
  obtain ⟨a,ha,b,hb,hab⟩ := hc.2.2 B ⟨m,(hB m).mpr rfl⟩ hproper
  have ha' := (hB a).mp ha
  have hlt : u m < u b := lt_of_le_of_ne (hm b (mem_univ _))
    (fun he => hb ((hB b).mpr he.symm))
  have hx : lap c u a < 0 := by
    unfold lap
    apply sum_neg'
    · intro j _
      exact mul_nonpos_of_nonneg_of_nonpos (hc.1 a j)
        (sub_nonpos.mpr (ha'.trans_le (hm j (mem_univ _))))
    · exact ⟨b,mem_univ _,mul_neg_of_pos_of_neg hab (sub_neg.mpr (ha'.trans_lt hlt))⟩
  exact hx.not_ge (hi a (hdis a ha))

lemma grounded_unique (hc : Network c) (hs : s.Nonempty)
    {u v : Vec V} (hu : Grounded c s π u) (hv : Grounded c s π v) : u = v := by
  have aux (x y : Vec V) (hx : Grounded c s π x) (hy : Grounded c s π y) :
      ∀ i, y i ≤ x i := by
    intro i
    apply sub_nonneg.mp
    exact minimum_principle hc hs (fun j => x j-y j)
      (fun j hj => by rw [hx.1 j hj,hy.1 j hj, sub_self])
      (fun j hj => by rw [lap_sub,hx.2 j hj,hy.2 j hj,sub_self]) i
  exact funext fun i => le_antisymm (aux v u hv hu i) (aux u v hu hv i)

lemma grounded_exists (hc : Network c) (hs : s.Nonempty) (π : Vec V) :
    ∃! t, Grounded c s π t := by
  classical
  let A : Vec V →ₗ[ℝ] Vec V :=
    { toFun := fun u i => if i ∈ s then u i else lap c u i
      map_add' := by
        intro u v
        ext i
        change (if i ∈ s then u i + v i else lap c (fun j => u j + v j) i) =
          (if i ∈ s then u i else lap c u i) + (if i ∈ s then v i else lap c v i)
        split <;> simp [lap_add]
      map_smul' := by
        intro a u
        ext i
        change (if i ∈ s then a*u i else lap c (fun j => a*u j) i) =
          a*(if i ∈ s then u i else lap c u i)
        split
        · rfl
        · unfold lap
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by ring }
  have inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h (i : V) : (if i ∈ s then u i else lap c u i) = 0 := congrFun hu i
    apply grounded_unique (π := (0 : Vec V)) hc hs
    · exact ⟨fun i hi => by simpa [hi] using h i,fun i hi => by simpa [hi] using h i⟩
    · exact ⟨fun _ _ => rfl,fun i _ => by simp [lap]⟩
  obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective.mp inj)
    (fun i => if i ∈ s then 0 else π i)
  have h (i : V) : (if i ∈ s then u i else lap c u i) =
      (if i ∈ s then 0 else π i) := congrFun hu i
  have hg : Grounded c s π u :=
    ⟨fun i hi => by simpa [hi] using h i,fun i hi => by simpa [hi] using h i⟩
  exact ⟨u,hg,fun _ hv => grounded_unique hc hs hv hg⟩

variable {f g y u v : Vec V} {X Y T U W Z A : Weights V} {β : ℝ}

lemma response_unique (hc : Network c) (hX : Response c f X) (hY : Response c f Y) :
    X = Y := by
  exact funext fun j => grounded_unique hc (singleton_nonempty j) (hX j) (hY j)

lemma response_exists (hc : Network c) (f : Vec V) : ∃! X, Response c f X := by
  choose X hX using fun j => (grounded_exists hc (singleton_nonempty j) f).exists
  exact ⟨X,hX,fun _ hY => response_unique hc hY hX⟩

lemma moments_exist (hc : Network c) (β : ℝ) (x : Vec V) :
    ∃! P : Weights V × Weights V, Moments c β x P.1 P.2 := by
  obtain ⟨X,hX,_⟩ := response_exists hc (fun i => 1+x i)
  choose U hU using fun j => (grounded_exists hc (singleton_nonempty j)
    (forcing β x (X j))).exists
  refine ⟨(X,U),⟨hX,hU⟩,?_⟩
  rintro ⟨Y,W⟩ ⟨hY,hW⟩
  have e : Y = X := response_unique hc hY hX
  subst Y
  exact Prod.ext rfl (funext fun j =>
    grounded_unique hc (singleton_nonempty j) (hW j) (hU j))

lemma lap_shift (c : Weights V) (u : Vec V) (a : ℝ) (i : V) :
    lap c (fun k => u k - a) i = lap c u i := by
  unfold lap
  refine sum_congr rfl fun j _ => ?_
  ring

lemma lap_scale (c : Weights V) (u : Vec V) (a : ℝ) (i : V) :
    lap c (fun k => a * u k) i = a * lap c u i := by
  unfold lap
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma constant_of_harmonic (hc : Network c) (hu : ∀ i, lap c u i = 0) (a i : V) :
    u i = u a := by
  have h : u = fun _ => u a := by
    have eq : (fun k => u k - u a) = (fun _ => 0 : Vec V) := by
      apply grounded_unique (π := fun _ => 0) hc (singleton_nonempty a)
      · constructor
        · intro j hj
          simp [mem_singleton.mp hj]
        · intro j _
          rw [lap_shift,hu]
      · exact ⟨fun _ _ => rfl,fun j _ => by simp [lap]⟩
    exact funext fun j => sub_eq_zero.mp (congrFun eq j)
  exact congrFun h i

lemma grounding [DecidableEq V] (hc : Network c) {a : V} (hu : Grounded c {a} f u) (i : V) :
    lap c u i = f i - (if i = a then ∑ k, f k else 0) := by
  classical
  have off (k) (hk : k ≠ a) : f k - lap c u k = 0 :=
    sub_eq_zero.mpr (hu.2 k (by simpa using hk)).symm
  by_cases hi : i = a
  · subst i
    rw [ite_eq_left rfl]
    have h : (∑ k, f k) = f a - lap c u a := by
      conv_lhs => rw [← sub_zero (∑ k, f k),← lap_total hc u,← sum_sub_distrib]
      exact sum_eq_single_of_mem a (mem_univ _) fun k _ hk => off k hk
    rw [h]
    ring
  rw [ite_eq_right hi,sub_zero]
  exact (sub_eq_zero.mp (off i hi)).symm

lemma ground_pair (hc : Network c) {a : V} (hu : Grounded c {a} f u) (v : Vec V) :
    pair u (lap c v) = pair v f - v a * (∑ i, f i) := by
  classical
  rw [adjoint hc]
  unfold pair
  simp_rw [grounding hc hu, mul_sub, mul_ite, mul_zero]
  rw [sum_sub_distrib]
  simp

lemma ground_sum (hc : Network c) {a : V} (ht : Grounded c {a} (fun _ => 1) t)
    (hu : Grounded c {a} f u) : (∑ i, u i) = pair t f := by
  have h := ground_pair hc ht u
  have h' := ground_pair hc hu t
  rw [adjoint hc t u,h',hu.1 a (mem_singleton_self _),ht.1 a (mem_singleton_self _)] at h
  simpa [pair] using h.symm

lemma energy_sum (hc : Network c) (u : Vec V) :
    2 * energy c u = ∑ i, ∑ j, c i j * (u i-u j)^2 := by
  let z := fun i j => u i * (c i j * (u i - u j))
  have h : energy c u = ∑ i, ∑ j, z i j := by simp [energy,pair,lap,z,mul_sum]
  rw [two_mul,h]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold z
  rw [hc.2.1 j i]
  ring

lemma energy_nn (hc : Network c) (u : Vec V) : 0 ≤ energy c u := by
  have h : 0 ≤ 2 * energy c u := by
    rw [energy_sum hc]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hc.1 i j) (sq_nonneg _)
  linarith

lemma lap_of_zero_energy (hc : Network c) (hu : energy c u = 0) (i : V) :
    lap c u i = 0 := by
  have h := (energy_sum hc u).symm
  rw [hu,mul_zero] at h
  have nn (k j : V) : 0 ≤ c k j * (u k - u j)^2 := mul_nonneg (hc.1 k j) (sq_nonneg _)
  have hi := (sum_eq_zero_iff_of_nonneg (fun k _ => sum_nonneg fun j _ => nn k j)).mp h i (mem_univ _)
  unfold lap
  refine sum_eq_zero fun j hj => ?_
  have hij := (sum_eq_zero_iff_of_nonneg (fun k _ => nn i k)).mp hi j hj
  rcases mul_eq_zero.mp hij with e|e
  · rw [e,zero_mul]
  · rw [sq_eq_zero_iff.mp e,mul_zero]

variable [Nonempty V]
local notation "N" => (Fintype.card V : ℝ)

lemma order_pos (V : Type) [Fintype V] [Nonempty V] : 0 < (Fintype.card V : ℝ) := by
  exact_mod_cast Fintype.card_pos

lemma const_sum (V : Type) [Fintype V] (a : ℝ) :
    ∑ _i : V, a = (Fintype.card V : ℝ) * a := by simp

lemma kemeny (hc : Network c) (ht : Response c (fun _ => 1) T) (i : V) :
    (∑ j, T j i) = scale T := by
  classical
  have h : ∀ a, lap c (fun k => ∑ j, T j k) a = 0 := by
    intro a
    have s : lap c (fun k => ∑ j, T j k) a = ∑ j, lap c (T j) a := by
      unfold lap
      simp_rw [← sum_sub_distrib, mul_sum]
      rw [sum_comm]
    rw [s]
    simp_rw [fun j => grounding hc (ht j) a]
    simp [sum_sub_distrib]
  have r (k : V) : (∑ j, T j k) = ∑ j, T j i := constant_of_harmonic hc h i k
  unfold scale readAt
  rw [← sum_div,sum_comm]
  simp_rw [r]
  rw [const_sum]
  field_simp [(order_pos V).ne']

lemma scale_nn (hc : Network c) (ht : Response c (fun _ => 1) T) : 0 ≤ scale T := by
  obtain ⟨i⟩ := (inferInstance : Nonempty V)
  rw [← kemeny hc ht i]
  refine sum_nonneg fun j _ => ?_
  exact minimum_principle hc (singleton_nonempty j) (T j) (ht j).1
    (fun a ha => by rw [(ht j).2 a ha]; exact zero_le_one) i

lemma mean_formula (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hx : Mass x K) (hX : Response c (fun i => 1+x i) X) :
    mean X = (1+K/N)*scale T/N := by
  unfold mean readAt
  simp_rw [fun j => ground_sum hc (ht j) (hX j)]
  unfold pair
  rw [← sum_div,sum_comm]
  simp_rw [← sum_mul, kemeny hc ht]
  rw [← mul_sum,sum_add_distrib,const_sum,hx.2]
  field_simp [(order_pos V).ne']

lemma contrast (hc : Network c) (hX : Response c f X) (hY : Response c g Y)
    (hm : (∑ i, f i) = ∑ i, g i) :
    (∀ i, lap c (offset X Y) i = g i - f i) ∧
    (∑ j, offset X Y j) = 0 ∧
    (∀ j i, Y j i - X j i = offset X Y i - offset X Y j) := by
  classical
  obtain ⟨a⟩ := (inferInstance : Nonempty V)
  let p : Vec V := fun i => Y a i - X a i
  have hp (i) : lap c p i = g i - f i := by
    unfold p
    rw [lap_sub,grounding hc (hY a),grounding hc (hX a),hm]
    ring
  have hp' (j : V) : (fun i => Y j i - X j i) = fun i => p i - p j := by
    apply grounded_unique (π := fun i => g i - f i) hc (singleton_nonempty j)
    · constructor
      · intro i hi
        simp [(hY j).1 i hi,(hX j).1 i hi]
      · intro i hi
        rw [lap_sub,(hY j).2 i hi,(hX j).2 i hi]
    · constructor
      · intro i hi
        simp [mem_singleton.mp hi]
      · intro i _
        rw [lap_shift,hp]
  have he : offset X Y = fun i => p i - (∑ k, p k)/N := by
    funext i
    have h := congrArg (fun r : Vec V => ∑ k, r k) (hp' i)
    change (∑ k, (Y i k-X i k)) = ∑ k, (p k - p i) at h
    rw [sum_sub_distrib,sum_sub_distrib,const_sum] at h
    unfold offset readAt
    field_simp [(order_pos V).ne']
    linarith
  rw [he]
  refine ⟨fun i => by rw [lap_shift,hp],?_,?_⟩
  · rw [sum_sub_distrib,const_sum]
    field_simp [(order_pos V).ne']
    ring
  · intro j i
    rw [show Y j i-X j i = p i - p j from congrFun (hp' j) i]
    ring

omit [Nonempty V] in
lemma flat_response (ht : Response c (fun _ => 1) T) (a : ℝ) :
    Response c (fun _ => a) (fun j i => a * T j i) := by
  intro j
  constructor
  · intro i hi
    simp [(ht j).1 i hi]
  · intro i hi
    rw [lap_scale,(ht j).2 i hi,mul_one]

lemma flat_difference (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hx : Mass x K) (hX : Response c (fun i => 1+x i) X) :
    (∀ i, lap c (departure T X K) i = x i-K/N) ∧
    (∑ i, departure T X K i) = 0 ∧
    ∀ j i, X j i - (1+K/N)*T j i = departure T X K i - departure T X K j := by
  have h : (∑ _ : V, (1+K/N)) = ∑ i, (1+x i) := by
    rw [const_sum,sum_add_distrib,const_sum,hx.2]
    field_simp [(order_pos V).ne']
  obtain ⟨a,b,d⟩ := contrast hc (flat_response ht (1+K/N)) hX h
  have eq : offset (fun j i => (1+K/N)*T j i) X = departure T X K := by
    funext j
    unfold departure offset readAt
    rw [← mul_sum]
    ring
  rw [eq] at a b d
  exact ⟨fun i => by rw [a]; ring,b,d⟩

lemma stored_formula (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hK : 0 < K) (hx : Mass x K) (hX : Response c (fun i => 1+x i) X) (β : ℝ) :
    stored β K x X = mean X + β + energy c (departure T X K)/K := by
  obtain ⟨hl,hs,hd⟩ := flat_difference hc ht hx hX
  let d := departure T X K
  have hr (i : V) : (∑ j, X j i) = (1+K/N)*scale T + N*d i := by
    have eq (j : V) : X j i = (1+K/N)*T j i + (d i - d j) := by
      rw [← hd j i]
      ring
    simp_rw [eq]
    rw [sum_add_distrib,← mul_sum,kemeny hc ht,sum_sub_distrib,const_sum,
      show (∑ j, d j) = 0 from hs,sub_zero]
  have he : energy c d = ∑ i, x i * d i := by
    unfold energy pair
    calc
      _ = ∑ i, (x i * d i - (K/N) * d i) := by
        refine sum_congr rfl fun i _ => ?_
        change d i * lap c (departure T X K) i = _
        rw [hl]
        ring
      _ = _ := by
        rw [sum_sub_distrib,← mul_sum,show (∑ i, d i) = 0 from hs,mul_zero,sub_zero]
  change stored β K x X = mean X+β+energy c d/K
  rw [he,mean_formula hc ht hx hX]
  unfold stored pair
  rw [sum_comm]
  simp_rw [← mul_sum,hr,mul_add]
  rw [sum_add_distrib,← sum_mul,hx.2]
  have hs' : (∑ i, x i * (N * d i)) = N * ∑ i, x i*d i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hs']
  field_simp [(order_pos V).ne',hK.ne']
  ring

lemma stored_sharp (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hK : 0 < K) (hx : Mass x K) (hX : Response c (fun i => 1+x i) X) (β : ℝ) :
    mean X + β ≤ stored β K x X ∧
    (stored β K x X = mean X + β ↔ ∀ i, x i = K/N) := by
  have hl := (flat_difference hc ht hx hX).1
  rw [stored_formula hc ht hK hx hX β]
  refine ⟨le_add_of_nonneg_right (div_nonneg (energy_nn hc _) hK.le),?_⟩
  rw [add_eq_left,div_eq_zero_iff,or_iff_left hK.ne']
  constructor
  · intro he i
    exact sub_eq_zero.mp ((hl i).symm.trans (lap_of_zero_energy hc he i))
  · intro h
    unfold energy pair
    exact sum_eq_zero fun i _ => by rw [hl,h i,sub_self,mul_zero]

omit [Nonempty V] in
lemma blend_mass (hx : Mass x K) (hy : Mass y K) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    Mass (blend a x y) K := by
  constructor
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha'.le) (hx.1 i))
      (mul_nonneg ha.le (hy.1 i))
  · unfold blend
    rw [sum_add_distrib,← mul_sum,← mul_sum,hx.2,hy.2]
    ring

omit [Nonempty V] in
lemma blend_response (hc : Network c) (hX : Response c (fun i => 1+x i) X)
    (hY : Response c (fun i => 1+y i) Y) {a : ℝ}
    (hZ : Response c (fun i => 1 + blend a x y i) Z) (j i : V) :
    Z j i = (1-a)*X j i + a*Y j i := by
  have e : Z j = fun k => (1-a)*X j k + a*Y j k := by
    apply grounded_unique hc (singleton_nonempty j) (hZ j)
    constructor
    · intro k hk
      simp [(hX j).1 k hk,(hY j).1 k hk]
    · intro k hk
      rw [lap_add,lap_scale,lap_scale,(hX j).2 k hk,(hY j).2 k hk]
      unfold blend
      ring
  exact congrFun e i

lemma positive_curve (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hu : ∀ i, lap c u i = y i - x i) (hxy : x ≠ y) :
    0 < curvature c T u := by
  have hp := order_pos V
  have he : 0 < energy c u := by
    apply lt_of_le_of_ne (energy_nn hc u)
    intro he
    apply hxy
    funext i
    exact (sub_eq_zero.mp ((hu i).symm.trans (lap_of_zero_energy hc he.symm i))).symm
  have hv : 0 < pair u u := by
    have hu' : ∃ i, u i ≠ 0 := by
      by_contra! hn
      exact he.ne' (by simp [energy,pair,hn])
    obtain ⟨i,hi⟩ := hu'
    exact sum_pos' (fun j _ => mul_self_nonneg (u j))
      ⟨i,mem_univ _,mul_self_pos.mpr hi⟩
  unfold curvature
  exact mul_pos (by positivity)
    (add_pos_of_nonneg_of_pos (mul_nonneg (scale_nn hc ht) he.le) (mul_pos hp hv))

/-- The change of the first moment equals the difference of a single
mean-zero potential. Its quadratic contribution collapses to two norms. -/
lemma quadratic (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hl : ∀ i, lap c u i = y i - x i) (hs : (∑ i, u i) = 0)
    (hd : ∀ j i, Y j i - X j i = u i - u j) :
    (∑ j, ∑ i, T j i * (y i-x i) * (Y j i-X j i)) =
      scale T * energy c u + N * pair u u := by
  have hj (j : V) : (∑ i, T j i * (y i-x i)) = -(u j*N) := by
    have hp := ground_pair hc (ht j) u
    unfold pair at hp
    simp_rw [hl] at hp
    simpa [hs,const_sum] using hp
  have linear : (∑ j, ∑ i, T j i * (y i - x i) * u i) =
      scale T * energy c u := by
    rw [sum_comm]
    unfold energy pair
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul,← sum_mul,kemeny hc ht,hl]
    ring
  simp_rw [hd,mul_sub (T _ _ * _),sum_sub_distrib]
  rw [linear]
  have hsec : (∑ j, ∑ i, T j i * (y i - x i) * u j) = -(N * pair u u) := by
    unfold pair
    rw [mul_sum,← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul,hj]
    ring
  rw [hsec,sub_neg_eq_add]

omit [Nonempty V] in
lemma second_sum (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hu : Moments c β x X U) :
    mean U = (∑ j, ∑ i, T j i * forcing β x (X j) i) / N^2 := by
  unfold mean readAt
  simp_rw [fun j => ground_sum hc (ht j) (hu.2 j)]
  unfold pair
  rw [← sum_div]
  ring

lemma second_mix (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hX : Moments c β x X U) (hY : Moments c β y Y W)
    {a : ℝ} (hZ : Moments c β (blend a x y) Z A)
    (hl : ∀ i, lap c u i = y i - x i) (hs : (∑ i, u i) = 0)
    (hd : ∀ j i, Y j i - X j i = u i - u j) :
    mean A = (1-a)*mean U + a*mean W - a*(1-a)*curvature c T u := by
  have step (j i : V) :
      T j i * forcing β (blend a x y) (Z j) i =
        (1-a)*(T j i * forcing β x (X j) i) +
        a*(T j i * forcing β y (Y j) i) -
        2*a*(1-a)*(T j i * (y i - x i) * (Y j i - X j i)) := by
    unfold forcing
    rw [blend_response hc hX.1 hY.1 hZ.1]
    unfold blend
    ring
  rw [second_sum hc ht hZ,second_sum hc ht hX,second_sum hc ht hY]
  have eq :
      (∑ j, ∑ i, T j i * forcing β (blend a x y) (Z j) i) =
        (1-a)*(∑ j, ∑ i, T j i * forcing β x (X j) i) +
        a*(∑ j, ∑ i, T j i * forcing β y (Y j) i) -
        2*a*(1-a)*(∑ j, ∑ i, T j i * (y i - x i) * (Y j i - X j i)) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => step j i
  rw [eq, quadratic hc ht hl hs hd]
  unfold curvature
  ring

theorem realMoments : RealMoments := by
  intro V _ _ c hc
  refine ⟨response_exists hc _,?_⟩
  intro T ht β K _hβ hK
  constructor
  · intro x hx
    refine ⟨moments_exist hc β x,?_⟩
    intro X U hX
    exact ⟨mean_formula hc ht hx hX.1,(flat_difference hc ht hx hX.1).1,
      stored_formula hc ht hK hx hX.1 β,stored_sharp hc ht hK hx hX.1 β⟩
  · intro x y hx hy X U Y W hX hY
    have hmass : (∑ i, (1+x i)) = ∑ i, (1+y i) := by
      rw [sum_add_distrib,sum_add_distrib,hx.2,hy.2]
    obtain ⟨hl,hs,hd⟩ := contrast hc hX.1 hY.1 hmass
    have eq (i) : lap c (offset X Y) i = y i - x i := by rw [hl]; ring
    have hpos := positive_curve hc ht eq
    refine ⟨eq,hs,hpos,?_⟩
    intro a ha ha'
    have hma := blend_mass hx hy ha ha'
    refine ⟨hma,?_⟩
    intro Z A hZ
    have hv : variance Z A = (1-a)*variance X U + a*variance Y W -
        a*(1-a)*curvature c T (offset X Y) := by
      unfold variance
      rw [second_mix hc ht hX hY hZ eq hs hd,
        mean_formula hc ht hx hX.1,mean_formula hc ht hy hY.1,mean_formula hc ht hma hZ.1]
      ring
    refine ⟨hv, fun hxy => ?_⟩
    rw [hv]
    exact sub_lt_self _ (mul_pos (mul_pos ha (sub_pos.mpr ha')) (hpos hxy))

/- Part II. Identification of the first variation. -/

omit [Nonempty V] in
lemma pair_comm (x y : Vec V) : pair x y = pair y x := by
  simp only [pair,mul_comm]

omit [Nonempty V] in
lemma pair_diff (x y z : Vec V) :
    pair x (fun i => y i - z i) = pair x y - pair x z := by
  simp [pair,mul_sub,sum_sub_distrib]

lemma green_symm (hc : Network c) (ht : Response c (fun _ => 1) T) (i j : V) :
    green T i j = green T j i := by
  have hh := adjoint hc (T j) (T i)
  rw [ground_pair hc (ht j),ground_pair hc (ht i)] at hh
  simp only [pair,mul_one,const_sum] at hh
  unfold green readAt
  field_simp [(order_pos V).ne']
  linarith

lemma green_zero (T : Weights V) (i : V) : ∑ j, green T i j = 0 := by
  unfold green readAt
  rw [← sum_div,sum_sub_distrib,const_sum,mul_div_cancel₀ _ (order_pos V).ne',sub_self,zero_div]

lemma green_lap [DecidableEq V] (hc : Network c) (ht : Response c (fun _ => 1) T)
    (i j : V) :
    lap c (green T j) i = (if i=j then 1 else 0) - 1/N := by
  have eq : green T j = fun k => (-1/N)*(T j k-readAt T j) := by
    funext k
    unfold green
    ring
  rw [eq,lap_scale,lap_shift,grounding hc (ht j),const_sum]
  split <;> field_simp [(order_pos V).ne'] <;> ring

lemma green_score (hc : Network c) (ht : Response c (fun _ => 1) T) (i : V) :
    score T i = 2*pair (readAt T) (readAt T) + N^2 * centrality (green T) i := by
  unfold score centrality pair
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [green_symm hc ht i j]
  unfold green
  rw [(ht j).1 j (mem_singleton_self j)]
  field_simp [(order_pos V).ne']
  ring

lemma act_adjoint (hc : Network c) (ht : Response c (fun _ => 1) T) (x y : Vec V) :
    pair x (act T y) = pair (act T x) y := by
  unfold act pair
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [green_symm hc ht j i]
  ring

lemma act_zero (hc : Network c) (ht : Response c (fun _ => 1) T) (x : Vec V) :
    ∑ i, act T x i = 0 := by
  unfold act pair
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  simp_rw [fun j => green_symm hc ht j i]
  rw [← sum_mul,green_zero,zero_mul]

lemma act_lap (hc : Network c) (ht : Response c (fun _ => 1) T) (x : Vec V) (i : V) :
    lap c (act T x) i = x i - (∑ j, x j)/N := by
  classical
  have hp : act T x = fun k => ∑ j, x j * green T j k := by
    funext k
    exact sum_congr rfl fun j _ => by rw [green_symm hc ht k j,mul_comm]
  rw [hp]
  have hs : lap c (fun k => ∑ j, x j * green T j k) i =
      ∑ j, x j * lap c (green T j) i := by
    unfold lap
    simp_rw [← sum_sub_distrib, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hs]
  simp_rw [green_lap hc ht,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero]
  simp [← sum_mul,div_eq_mul_inv]

omit [Nonempty V] in
lemma act_eval (T : Weights V) (x : Vec V) (j : V) :
    act T x j = (readAt T j * (∑ i, x i) - pair (T j) x)/N := by
  unfold act green pair
  simp_rw [div_mul_eq_mul_div,sub_mul]
  rw [← sum_div,sum_sub_distrib,← mul_sum]

omit [Nonempty V] in
lemma act_departure (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hx : Mass x K) (hX : Response c (fun i => 1+x i) X) :
    act T x = departure T X K := by
  funext j
  rw [act_eval,hx.2,departure]
  unfold readAt
  rw [ground_sum hc (ht j) (hX j)]
  simp only [pair,mul_add,mul_one,sum_add_distrib]
  ring

lemma act_uniform (T : Weights V) (K : ℝ) : act T (uniform V K) = 0 := by
  funext i
  simp only [act,uniform,pair,← sum_mul,green_zero,zero_mul,Pi.zero_apply]

omit [Nonempty V] in
lemma act_sub (T : Weights V) (x y : Vec V) :
    act T (fun i => y i-x i) = fun i => act T y i-act T x i := by
  funext i
  exact pair_diff _ _ _

omit [Nonempty V] in
lemma moment_offset (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hx : Mass x K) (hy : Mass y K) (hX : Moments c β x X U) (hY : Moments c β y Y W) :
    act T (fun i => y i-x i) = offset X Y := by
  rw [act_sub,act_departure hc ht hx hX.1,act_departure hc ht hy hY.1]
  funext i
  unfold departure offset
  ring

lemma uniform_mass (V : Type) [Fintype V] [Nonempty V] {K : ℝ} (hK : 0 < K) :
    Mass (uniform V K) K := by
  exact ⟨fun _ => (div_pos hK (order_pos V)).le,
    by unfold uniform; rw [const_sum,mul_div_cancel₀ _ (order_pos V).ne']⟩

lemma price_lap (hc : Network c) (ht : Response c (fun _ => 1) T) (hx : Mass x K) (i : V) :
    lap c (lap c (price T K x)) i = (1+K/N)*lap c (lap c (score T)) i +
      2*scale T * lap c x i + 2*N*(x i - K/N) := by
  have h : lap c (price T K x) = fun j =>
      (1+K/N)*lap c (score T) j + 2*scale T * (x j-K/N) + 2*N*act T x j := by
    funext j
    unfold price
    rw [lap_add,lap_add,lap_scale,lap_scale,lap_scale,act_lap hc ht,act_lap hc ht,
      hx.2,act_zero hc ht,zero_div,sub_zero]
  rw [h,lap_add,lap_add,lap_scale,lap_scale,lap_scale,lap_shift,act_lap hc ht,hx.2]

omit [Nonempty V] in
lemma unroll_score (T : Weights V) (z : Vec V) :
    pair (score T) z = ∑ j, ∑ i, T j i * (T j i + readAt T j) * z i := by
  unfold pair score
  simp only [sum_mul]
  rw [sum_comm]

lemma empty_term (hc : Network c) (ht : Response c (fun _ => 1) T)
    {z u : Vec V} (hz : (∑ i, z i) = 0) (hu : (∑ i, u i) = 0) (hl : lap c u = z)
    (w β : ℝ) :
    (∑ j, ∑ i, T j i * (w*(z i*T j i + (u i - u j)) + β*z i)) =
      w*pair (score T) z := by
  have row (j : V) : (∑ i, T j i * z i) = -(u j*N) := by
    have hh := ground_pair hc (ht j) u
    rw [hl] at hh
    simpa only [pair,mul_one,hu,const_sum,zero_sub] using hh
  have fresh (y : Vec V) (hy : (∑ i, y i)=0) : (∑ j, ∑ i, T j i * y i) = 0 := by
    rw [sum_comm]
    simp_rw [← sum_mul,kemeny hc ht]
    rw [← mul_sum,hy,mul_zero]
  have e (j : V) :
      (∑ i, T j i * (w*(z i*T j i + (u i - u j)) + β*z i)) =
      w*(∑ i, T j i*(T j i+readAt T j)*z i) +
        w*(∑ i, T j i*u i) + β*(∑ i, T j i*z i) := by
    have e1 : (∑ i, T j i * u j) + (∑ i, T j i * z i) * readAt T j = 0 := by
      rw [← sum_mul,row,readAt]
      field_simp [(order_pos V).ne']
      ring
    have e2 (i : V) :
        T j i * (w*(z i*T j i+(u i-u j))+β*z i) =
          w*(T j i*(T j i+readAt T j)*z i) + w*(T j i*u i) +
          β*(T j i*z i) - w*(T j i*u j+(T j i*z i)*readAt T j) := by ring
    simp_rw [e2,sum_sub_distrib,sum_add_distrib,← mul_sum]
    rw [sum_add_distrib,← sum_mul _ _ (readAt T j),e1,mul_zero,sub_zero]
  simp_rw [e,sum_add_distrib,← mul_sum]
  rw [fresh u hu,fresh z hz,unroll_score]
  ring

def objective (T : Weights V) (K : ℝ) (x : Vec V) :=
  (1+K/N)*pair (score T) x + scale T * pair x (act T x) + N * pair (act T x) (act T x)

lemma centered_energy (hc : Network c) (ht : Response c (fun _ => 1) T) (x : Vec V) :
    energy c (act T x) = pair x (act T x) := by
  rw [energy]
  have he : lap c (act T x) = fun i => x i - (∑ j, x j)/N := funext (act_lap hc ht x)
  rw [he,pair_diff,pair_comm (act T x) x]
  simp [pair,← sum_mul,act_zero hc ht]

lemma from_uniform (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hK : 0 < K) (hx : Mass x K) (hX : Moments c β x X U)
    (hZ : Moments c β (uniform V K) Z A) :
    variance X U - variance Z A =
      (2/N^2) * (objective T K x - objective T K (uniform V K)) := by
  let w := 1+K/N
  let z := fun i => x i - uniform V K i
  let u := act T x
  have huz : (∑ i, u i) = 0 := act_zero hc ht x
  have hz : (∑ i, z i) = 0 := by
    unfold z
    rw [sum_sub_distrib,hx.2,(uniform_mass V hK).2,sub_self]
  have hl : lap c u = z := by
    funext i
    unfold u z uniform
    rw [act_lap hc ht,hx.2]
  have h0 : Z = fun j i => w*T j i := response_unique hc hZ.1 (flat_response ht w)
  have hd (j i : V) : X j i - Z j i = u i - u j := by
    rw [h0]
    dsimp [u,w]
    rw [act_departure hc ht hx hX.1]
    exact (flat_difference hc ht hx hX.1).2.2 j i
  have aux (j i : V) :
      T j i * forcing β x (X j) i - T j i * forcing β (uniform V K) (Z j) i =
       2 * (T j i * (w*(z i*T j i + (u i-u j)) + β*z i) +
          T j i * (x i - uniform V K i) * (X j i-Z j i)) := by
    rw [← hd j i,h0]
    unfold forcing z uniform w
    ring
  have hh : mean U - mean A =
      (2/N^2) * (w*pair (score T) z + (scale T * energy c u + N*pair u u)) := by
    rw [second_sum hc ht hX,second_sum hc ht hZ,← sub_div,← sum_sub_distrib]
    simp_rw [← sum_sub_distrib,aux,← mul_sum,sum_add_distrib]
    rw [empty_term hc ht hz huz hl,quadratic hc ht (congrFun hl) huz hd]
    ring
  unfold variance
  rw [mean_formula hc ht hx hX.1,mean_formula hc ht (uniform_mass V hK) hZ.1,sub_sub_sub_cancel_right,hh]
  unfold objective
  rw [act_uniform]
  simp only [u,z,w,centered_energy hc ht,pair_diff]
  simp only [pair,Pi.zero_apply,mul_zero,sum_const_zero]
  ring

omit [Nonempty V] in
lemma pair_diff_left (x y z : Vec V) :
    pair (fun i => x i-y i) z = pair x z - pair y z := by
  simp [pair,sub_mul,sum_sub_distrib]

omit [Nonempty V] in
lemma pair_price (T : Weights V) (K : ℝ) (x y : Vec V) :
    pair (price T K x) y = (1+K/N)*pair (score T) y +
    2*scale T * pair (act T x) y + 2*N * pair (act T (act T x)) y := by
  simp only [price,pair,add_mul,sum_add_distrib,mul_assoc,← mul_sum]

lemma objective_delta (hc : Network c) (ht : Response c (fun _ => 1) T)
    (K : ℝ) (x y : Vec V) :
    let z := fun i => y i-x i
    objective T K y - objective T K x = pair (price T K x) z +
      (scale T * energy c (act T z) + N * pair (act T z) (act T z)) := by
  dsimp only
  rw [pair_price,centered_energy hc ht,act_sub]
  unfold objective
  simp only [pair_diff,pair_diff_left]
  rw [← act_adjoint hc ht (act T x) y,← act_adjoint hc ht (act T x) x,
    pair_comm (act T x) (act T y),pair_comm (act T x) x,pair_comm (act T x) y,
    act_adjoint hc ht y x,pair_comm (act T y) x]
  ring

lemma variance_delta (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hK : 0 < K) (hx : Mass x K) (hy : Mass y K) (hX : Moments c β x X U)
    (hY : Moments c β y Y W) :
    variance Y W - variance X U =
      (2/N^2) * pair (price T K x) (fun i => y i - x i) + curvature c T (offset X Y) := by
  obtain ⟨⟨Z,A⟩,hZ,_⟩ := moments_exist hc β (uniform V K)
  have he : variance Y W - variance X U = (2/N^2) * (objective T K y - objective T K x) := by
    linarith [from_uniform hc ht hK hy hY hZ,from_uniform hc ht hK hx hX hZ]
  rw [he,objective_delta hc ht]
  rw [moment_offset hc ht hx hy hX hY]
  unfold curvature
  ring

lemma flat_price (T : Weights V) (K : ℝ) (i : V) :
    price T K (uniform V K) i = (1+K/N)*score T i := by
  simp [price,act_uniform,show act T 0 = 0 from funext fun i => by simp [act,pair]]

omit [Nonempty V] in
lemma exchange (hx : Mass x K) (g : Vec V) :
    supportTest x g ↔ ∀ y, Mass y K → 0 ≤ pair g (fun i => y i-x i) := by
  classical
  constructor
  · intro hs y hy
    rw [pair_diff]
    by_cases hpos : 0 < K
    · have hcomp (j : V) : pair g x ≤ g j*K := by
        unfold pair
        rw [← hx.2,mul_sum]
        apply sum_le_sum
        intro i _
        rcases (hx.1 i).eq_or_lt with he|hp
        · rw [← he,mul_zero,mul_zero]
        exact mul_le_mul_of_nonneg_right (hs i j hp) hp.le
      have hh : pair g x * K ≤ pair g y * K := by
        calc
          _ = ∑ j, pair g x * y j := by rw [← mul_sum,hy.2]
          _ ≤ ∑ j, (g j*K) * y j := sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hcomp j) (hy.1 j)
          _ = _ := by
            unfold pair
            rw [sum_mul]
            exact sum_congr rfl fun _ _ => by ring
      exact sub_nonneg.mpr (le_of_mul_le_mul_right hh hpos)
    have hnil (w : Vec V) (h : Mass w K) : w = 0 := by
      have hu : (∑ i, w i) = 0 := le_antisymm (h.2.le.trans (not_lt.mp hpos))
        (sum_nonneg fun i _ => h.1 i)
      funext i
      exact (sum_eq_zero_iff_of_nonneg (fun i _ => h.1 i)).mp hu i (mem_univ i)
    rw [hnil x hx,hnil y hy,sub_self]
  · intro h i j hpos
    let y : Vec V := fun k => x k - (if k=i then x i else 0) + (if k=j then x i else 0)
    have hy : Mass y K := by
      refine ⟨?_,?_⟩
      · intro k
        dsimp [y]
        split
        · subst k
          split <;> linarith
        · split <;> linarith [hx.1 k]
      · simp [y,sum_add_distrib,sum_sub_distrib,hx.2]
    have he : pair g (fun k => y k-x k) = (g j-g i)*x i := by
      have hh (k : V) : y k-x k = (if k=j then x i else 0) - (if k=i then x i else 0) := by
        unfold y
        ring
      simp [pair,hh,mul_sub,sum_sub_distrib,mul_ite,sub_mul]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (he ▸ h _ hy) hpos)

lemma exact_support (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hb : 0 < β) (hK : 0 < K) (hx : Mass x K) :
    Minimizes c β K x ↔ supportTest x (price T K x) := by
  rw [exchange hx]
  have hn := order_pos V
  have hscale : 0 < 2/N^2 := by positivity
  have hth := (realMoments V c hc).2 T ht β K hb hK
  constructor
  · intro hm y hy
    by_contra! hneg
    have hne : x ≠ y := by
      intro he
      subst y
      simp [pair] at hneg
    obtain ⟨⟨X,U⟩,hX,_⟩ := moments_exist hc β x
    obtain ⟨⟨Y,W⟩,hY,_⟩ := moments_exist hc β y
    obtain ⟨_,_,hp,hmix⟩ := hth.2 x y hx hy X U Y W hX hY
    let l := (2/N^2) * pair (price T K x) (fun i => y i-x i)
    let q := curvature c T (offset X Y)
    have hl : l < 0 := mul_neg_of_pos_of_neg hscale hneg
    have hq : 0 < q := hp hne
    have hf : 0 < min 1 (-l/q) := lt_min zero_lt_one (div_pos (neg_pos.mpr hl) hq)
    obtain ⟨a,ha,ham⟩ := exists_between hf
    obtain ⟨ha1,haq⟩ := lt_min_iff.mp ham
    have hbad : a * (l+a*q) < 0 := mul_neg_of_pos_of_neg ha (by linarith [(lt_div_iff₀ hq).mp haq])
    obtain ⟨hza,hqz⟩ := hmix a ha ha1
    obtain ⟨⟨Z,A⟩,hZ,_⟩ := moments_exist hc β (blend a x y)
    have heq : variance Y W - variance X U = l+q := variance_delta hc ht hK hx hy hX hY
    have hle := hm.2 X U hX _ hza Z A hZ
    rw [(hqz Z A hZ).1] at hle
    change variance X U ≤ (1-a)*variance X U+a*variance Y W-a*(1-a)*q at hle
    nlinarith
  · intro hs
    refine ⟨hx,?_⟩
    intro X U hX y hy Y W hY
    by_cases he : x=y
    · subst y
      have heq := (moments_exist hc β x).unique (y₁:=(X,U)) (y₂:=(Y,W)) hX hY
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      exact le_rfl
    have hp := (hth.2 x y hx hy X U Y W hX hY).2.2.1 he
    exact sub_nonneg.mp (by
      rw [variance_delta hc ht hK hx hy hX hY]
      exact add_nonneg (mul_nonneg hscale.le (hs y hy)) hp.le)

lemma uniform_criterion (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hb : 0 < β) (hK : 0 < K) :
    Minimizes c β K (uniform V K) ↔ Flat (score T) := by
  rw [exact_support hc ht hb hK (uniform_mass V hK)]
  have hp := div_pos hK (order_pos V)
  have hpos : 0 < 1+K/N := by positivity
  constructor
  · intro h i j
    have hi := h i j hp
    have hj := h j i hp
    rw [flat_price,flat_price] at hi hj
    exact mul_left_cancel₀ hpos.ne' (le_antisymm hi hj)
  · intro h i j _
    rw [flat_price,flat_price,h i j]

lemma central_iff (hc : Network c) (ht : Response c (fun _ => 1) T) :
    Flat (score T) ↔ Flat (centrality (green T)) := by
  constructor
  · intro h i j
    have he := h i j
    rw [green_score hc ht,green_score hc ht] at he
    exact mul_left_cancel₀ (pow_ne_zero _ (order_pos V).ne') (add_left_cancel he)
  · intro h i j
    rw [green_score hc ht,green_score hc ht,h i j]

omit [Nonempty V] in
lemma mass_compact (V : Type) [Fintype V] (K : ℝ) :
    IsCompact {x : Vec V | Mass x K} := by
  have he : {x : Vec V | Mass x K} =
      Set.Icc (0 : Vec V) (fun _ => K) ∩ {x : Vec V | (∑ i, x i) = K} := by
    ext x
    constructor
    · rintro ⟨hn,hs⟩
      refine ⟨⟨hn,fun i => ?_⟩,hs⟩
      exact (single_le_sum (f:=x) (fun j _ => hn j) (mem_univ i)).trans hs.le
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

omit [Nonempty V] in
lemma continuous_objective (T : Weights V) (K : ℝ) :
    Continuous (objective T K) := by
  unfold objective pair act pair
  fun_prop

lemma unique_minimum (hc : Network c) (ht : Response c (fun _ => 1) T)
    (hb : 0 < β) (hK : 0 < K) : ∃! x, Minimizes c β K x := by
  have hne : {x : Vec V | Mass x K}.Nonempty := ⟨uniform V K,uniform_mass V hK⟩
  obtain ⟨x,hx,hm⟩ := (mass_compact V K).exists_isMinOn hne
    (continuous_objective T K).continuousOn
  change Mass x K at hx
  have h0 : Minimizes c β K x := by
    refine ⟨hx,?_⟩
    intro X U hX y hy Y W hY
    obtain ⟨⟨Z,A⟩,hZ,_⟩ := moments_exist hc β (uniform V K)
    have hle : objective T K x ≤ objective T K y := hm hy
    have hn := order_pos V
    have hle' := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2/N^2 by positivity)
    linarith [from_uniform hc ht hK hy hY hZ,from_uniform hc ht hK hx hX hZ]
  refine ⟨x,h0,?_⟩
  intro y hy
  by_contra hne'
  obtain ⟨⟨X,U⟩,hX,_⟩ := moments_exist hc β x
  obtain ⟨⟨Y,W⟩,hY,_⟩ := moments_exist hc β y
  have hp := (((realMoments V c hc).2 T ht β K hb hK).2 x y hx hy.1 X U Y W hX hY).2.2.1 (Ne.symm hne')
  have hg := (exchange hx _).mp ((exact_support hc ht hb hK hx).mp h0) y hy.1
  have hn := order_pos V
  have hpos : variance X U < variance Y W := by
    apply sub_pos.mp
    rw [variance_delta hc ht hK hx hy.1 hX hY]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hg) hp
  exact hpos.not_ge (hy.2 _ _ hY _ hx _ _ hX)

/- Two weighted complete graphs separate the outlet means from the sensitivity. -/
lemma positive_blocks {n : ℕ} {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    Network (blocks n a b d) := by
  have hpos (i j : Fin n) (h : i ≠ j) : 0 < blocks n a b d i j := by
    unfold blocks
    rw [ite_eq_right h]
    split_ifs <;> assumption
  refine ⟨fun i j => ?_, fun i j => ?_, ?_⟩
  · by_cases h : i = j
    · simp [blocks, h]
    · exact (hpos i j h).le
  · by_cases h : i = j
    · rw [h]
    simp only [blocks, ite_eq_right h, ite_eq_right (Ne.symm h)]
    split_ifs <;> rfl
  · intro s hs hne
    obtain ⟨i,hi⟩ := hs
    obtain ⟨j,hj⟩ : ∃ j, j ∉ s := by
      by_contra! hf
      exact hne (eq_univ_of_forall hf)
    exact ⟨i,hi,j,hj,hpos i j (by rintro rfl; contradiction)⟩

def fourT : Weights (Fin 4) := fun j i =>
  if i = j then 0 else if i.val < 2 then 8 else if j.val < 2 then 7 else 10

def fiveT : Weights (Fin 5) := fun j i =>
  if i = j then 0 else if i.val < 2 then (if j.val < 2 then 16 else 14)
    else if j.val < 2 then 14 else 15

set_option maxHeartbeats 3400000 in
lemma four_response : Response four (fun _ => 1) fourT := by
  intro j
  constructor
  · simp [fourT]
  · intro i hi
    fin_cases i <;> fin_cases j <;> simp at hi <;>
      norm_num [fourT, lap, four, blocks, Fin.sum_univ_succ]

set_option maxHeartbeats 4500000 in
lemma five_response : Response five (fun _ => 1) fiveT := by
  intro j
  constructor
  · simp [fiveT]
  · intro i hi
    fin_cases i <;> fin_cases j <;> simp at hi <;>
      norm_num [fiveT, lap, five, blocks, Fin.sum_univ_succ]

set_option maxHeartbeats 3500000 in
lemma separation : Separation := by
  refine ⟨⟨positive_blocks (by norm_num) (by norm_num) (by norm_num),
    fourT, four_response, ?_, ?_⟩, ⟨positive_blocks (by norm_num) (by norm_num)
    (by norm_num), fiveT, five_response, ?_, ?_⟩⟩
  · intro he
    have h := he 0 2
    norm_num [readAt, fourT, Fin.sum_univ_succ] at h
  · have h (i) : score fourT i = 340 := by
      fin_cases i <;> norm_num [score, readAt, fourT, Fin.sum_univ_succ]
    exact fun i j => (h i).trans (h j).symm
  · have h (i) : readAt fiveT i = 58/5 := by
      fin_cases i <;> norm_num [readAt, fiveT, Fin.sum_univ_succ]
    exact fun i j => (h i).trans (h j).symm
  · intro he
    have h := he 0 2
    norm_num [score, readAt, fiveT, Fin.sum_univ_succ] at h

theorem solution : PoreCriterionTarget := by
  refine ⟨realMoments, separation, ?_⟩
  intro V _ _ _ c hc T ht n G
  refine ⟨green_symm hc ht, green_zero T, green_lap hc ht, green_score hc ht, ?_⟩
  intro β K hb hK
  have hu := uniform_criterion hc ht hb hK
  refine ⟨unique_minimum hc ht hb hK, hu, hu.trans (central_iff hc ht), ?_⟩
  intro x hx
  refine ⟨exact_support hc ht hb hK hx, price_lap hc ht hx, ?_⟩
  intro y hy X U Y W hX hY
  exact variance_delta hc ht hK hx hy hX hY

end
end PoreCriterion
