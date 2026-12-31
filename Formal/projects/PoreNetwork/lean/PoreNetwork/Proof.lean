module

public import PoreNetwork.Target
import Mathlib.Tactic

@[expose] public section

namespace PoreNetwork
open Finset

variable {V : Type} [Fintype V] {c : Weights V} {s : Finset V}
  {π ρ x t z : Vec V} {K ε : ℚ}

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
  let A : Vec V →ₗ[ℚ] Vec V :=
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

variable {f g y u v : Vec V} {X Y T U W Z A : Weights V} {β : ℚ}

lemma response_unique (hc : Network c) (hX : Response c f X) (hY : Response c f Y) :
    X = Y := by
  exact funext fun j => grounded_unique hc (singleton_nonempty j) (hX j) (hY j)

lemma response_exists (hc : Network c) (f : Vec V) : ∃! X, Response c f X := by
  choose X hX using fun j => (grounded_exists hc (singleton_nonempty j) f).exists
  exact ⟨X,hX,fun _ hY => response_unique hc hY hX⟩

lemma moments_exist (hc : Network c) (β : ℚ) (x : Vec V) :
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

lemma lap_shift (c : Weights V) (u : Vec V) (a : ℚ) (i : V) :
    lap c (fun k => u k - a) i = lap c u i := by
  unfold lap
  refine sum_congr rfl fun j _ => ?_
  ring

lemma lap_scale (c : Weights V) (u : Vec V) (a : ℚ) (i : V) :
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
local notation "N" => (Fintype.card V : ℚ)

lemma order_pos (V : Type) [Fintype V] [Nonempty V] : 0 < (Fintype.card V : ℚ) := by
  exact_mod_cast Fintype.card_pos

lemma const_sum (V : Type) [Fintype V] (a : ℚ) :
    ∑ _i : V, a = (Fintype.card V : ℚ) * a := by simp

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
lemma flat_response (ht : Response c (fun _ => 1) T) (a : ℚ) :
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
    (hK : 0 < K) (hx : Mass x K) (hX : Response c (fun i => 1+x i) X) (β : ℚ) :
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
    (hK : 0 < K) (hx : Mass x K) (hX : Response c (fun i => 1+x i) X) (β : ℚ) :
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
lemma blend_mass (hx : Mass x K) (hy : Mass y K) {a : ℚ} (ha : 0 < a) (ha' : a < 1) :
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
    (hY : Response c (fun i => 1+y i) Y) {a : ℚ}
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
    {a : ℚ} (hZ : Moments c β (blend a x y) Z A)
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

theorem solution : PoreNetworkTarget := by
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

end PoreNetwork
