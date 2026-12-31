module

public import PoreLimit.Target
import Mathlib.Tactic

@[expose] public section

namespace PoreLimit

noncomputable section
open PorePath PoreCriterion Filter Topology

variable {n s a i j : ℕ} {K A S : ℝ}

/- I. A one-sided rational comparison for the screened endpoint. -/

def topPoly (A s : ℝ) := 2*(12*A+2*s*(s-2))
def botPoly (A s : ℝ) := s*(12*A+(s+1)*(s-2))

lemma bot_pos (hA : 1 ≤ A) {s : ℝ} (hs : 1 ≤ s) : 0 < botPoly A s := by
  unfold botPoly
  apply mul_pos (by linarith)
  nlinarith

lemma step_lower (hA : 1 ≤ A) {d : ℝ} (hd : 1 ≤ d) (hS : 0 < S)
    (ih : topPoly A d ≤ botPoly A d*S) :
    topPoly A (d+2) ≤ botPoly A (d+2)*(1-shrink A S) := by
  have ha : 0 < A := by linarith
  have hden : 0 < A+1+A*S := by positivity
  have h1 : 0 ≤ botPoly A (d+2) - topPoly A (d+2) := by
    rw [show botPoly A (d+2) - topPoly A (d+2) = d*(12*A+d^2+d-2) by
      unfold botPoly topPoly; ring]
    exact mul_nonneg (by linarith) (by nlinarith)
  have h2 : 0 ≤ d^2*(d-1)*(d+1)*(16*A+d^2-4) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith))
      (by nlinarith)
  rw [show 1-shrink A S = (1+A*S)/(A+1+A*S) by unfold shrink; field_simp; ring,
    ← mul_div_assoc,le_div_iff₀ hden]
  apply le_of_mul_le_mul_left _ (bot_pos hA hd)
  have g := mul_nonneg (mul_nonneg ha.le h1) (sub_nonneg.mpr ih)
  unfold botPoly topPoly at g ⊢
  linarith only [g,h2]

lemma profile_lower (hA : 1 ≤ A) (hs : 0 < s) :
    topPoly A s ≤ botPoly A s * profile A s 0 := by
  cases s with
  | zero => omega
  | succ s =>
    induction s using Nat.twoStepInduction with
    | zero => norm_num [topPoly,botPoly,profile]; linarith
    | one => norm_num [topPoly,botPoly,profile]
    | more k ih _ =>
      change topPoly A ((k.succ+2:ℕ):ℝ) ≤
        botPoly A ((k.succ+2:ℕ):ℝ)*profile A (k.succ+2) 0
      rw [(profile_step (Nat.succ_pos k)).1,Nat.cast_add,Nat.cast_ofNat]
      exact step_lower hA (by exact_mod_cast (Nat.succ_pos k))
        (screen (by linarith : 0 < A) (Nat.succ_pos k)).left (ih (by omega))

/- II. Affine numerator of each trial rim. -/

def testPoly (n a s S K : ℝ) : ℝ :=
  let B := n+2*K
  let H := s*B-n*K
  (2*B-H*S)*(n^2-1)-(1-S)*(3*a*H+2*a*(a-1)*B)

lemma room_large (hn : 3 ≤ n) : 1 ≤ alpha n := by
  have : (3:ℝ) ≤ n := by exact_mod_cast hn
  unfold alpha
  nlinarith

lemma rim_scaled (hn : 3 ≤ n) (ha : 2*a < n) (K : ℝ) :
    2*(n:ℝ)*((n:ℝ)^2-1)*(1-ratio a*(1-tip n a))*rim n K a =
      testPoly n a (n-2*a) (tip n a) K := by
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hq : (0:ℝ) < (n:ℝ)^2-1 := by nlinarith
  rw [rim, mul_assoc (2*(n:ℝ)*((n:ℝ)^2-1)), mul_div_cancel₀ _ (denom hn ha).ne']
  unfold testPoly cost gap alpha base force
  dsimp only
  field_simp
  ring

lemma tip_lt (hn : 3 ≤ n) (hs : 3 ≤ n-2*a) : tip n a < 1 := by
  obtain ⟨d,hd,e⟩ : ∃ d : ℕ, 0 < d ∧ n-2*a=d+2 := ⟨n-2*a-2,by omega,by omega⟩
  have hA := alpha_pos hn
  have h := (screen hA hd).left
  unfold tip
  rw [e,(profile_step hd).1]
  exact sub_lt_self _ (by unfold shrink; positivity)

lemma poly_increases {a s m : ℝ} (ha : 0 ≤ a) (hs : 3 ≤ s) (hm : m=2*a+s)
    (hS : 0 < S) (h1 : S < 1) (hl : 2 ≤ s*S) (hu : s*S < 4) :
    testPoly m a s S 0 < testPoly m a s S 1 := by
  have hq : 0 < m^2-1 := by nlinarith
  have hd : 3*s < 2*S*(m^2-1) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ s by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right hl hq.le,
      show 3*s^2 < 4*(m^2-1) by nlinarith]
  have he : 0 < 2*S*(m^2-1) - (1-S)*(3*s-2*a-4) := by
    nlinarith only [hd,mul_pos hS (show 0 < s by linarith),
      mul_pos (sub_pos.mpr h1) (show 0 < 2*a+4 by linarith)]
  subst m
  unfold testPoly
  dsimp only
  linarith only [mul_nonneg ha he.le,mul_pos (sub_pos.mpr hu) hq]

set_option maxHeartbeats 600000 in
lemma poly_below {a s m : ℝ} (ha : 0 ≤ a) (hs : 3 ≤ s) (hm : m=2*a+s)
    (h : topPoly ((m^2-1)/6) s ≤ botPoly ((m^2-1)/6) s * S) :
    testPoly m a s S ((s-2)/4) < 0 := by
  let A := (m^2-1)/6
  let B := m+2*((s-2)/4)
  let H := s*B-m*((s-2)/4)
  let C := 3*a*H+2*a*(a-1)*B
  let D := H*(m^2-1)-C
  let E := 2*B*(m^2-1)-C
  obtain ⟨t,ht,et⟩ : ∃ t : ℝ, 0 ≤ t ∧ s=t+3 := ⟨s-3,by linarith,by ring⟩
  have hd : 0 < D := by
    rw [show D = (24*a^3*t + 72*a^3 + 44*a^2*t^2 + 242*a^2*t + 342*a^2 +
      26*a*t^3 + 215*a*t^2 + 600*a*t + 555*a + 5*t^4 + 58*t^3 + 247*t^2 +
      458*t + 312)/4 by unfold D C H B; rw [hm,et]; ring]
    positivity
  have hdiff : 0 < D*topPoly A s - E*botPoly A s := by
    rw [show D*topPoly A s - E*botPoly A s = (t+1)*(48*a^4*t + 48*a^4 +
      120*a^3*t^2 + 432*a^3*t + 312*a^3 + 114*a^2*t^3 + 708*a^2*t^2 +
      1338*a^2*t + 744*a^2 + 45*a*t^4 + 393*a*t^3 + 1227*a*t^2 + 1623*a*t +
      768*a + 4*t^5 + 48*t^4 + 224*t^3 + 516*t^2 + 600*t + 288)/4 by
        unfold D E C H B topPoly botPoly A; rw [hm,et]; ring]
    positivity
  rw [show testPoly m a s S ((s-2)/4) = E - D*S by
    unfold testPoly E D C H B; dsimp only; ring]
  apply lt_of_mul_lt_mul_left _ (bot_pos (by unfold A; nlinarith : 1 ≤ A)
    (by linarith : 1 ≤ s)).le
  change topPoly A s ≤ botPoly A s*S at h
  linarith only [mul_le_mul_of_nonneg_left h hd.le,hdiff]

lemma weight_pos (hn : 3 ≤ n) (ha : 2*a < n) :
    0 < 2*(n:ℝ)*((n:ℝ)^2-1)*(1-ratio a*(1-tip n a)) := by
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hq : (0:ℝ) < (n:ℝ)^2-1 := by nlinarith
  have := denom hn ha
  positivity

lemma rim_affine (hn : 3 ≤ n) (ha : 2*a < n) (K : ℝ) :
    rim n K a = rim n 0 a + (rim n 1 a - rim n 0 a)*K := by
  apply mul_left_cancel₀ (weight_pos hn ha).ne'
  rw [mul_add,← mul_assoc _ (_-_),mul_sub _ (rim n 1 a),rim_scaled hn ha,rim_scaled hn ha,rim_scaled hn ha]
  unfold testPoly
  dsimp only
  ring

lemma real_width (ha : 2*a < n) : ((n-2*a : ℕ):ℝ) = n-2*(a:ℝ) := by
  rw [Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat]

lemma rim_signs (hs : 3 ≤ n-2*a) :
    rim n 0 a < rim n 1 a ∧ rim n (floorMass (n-2*a)) a < 0 := by
  have hn : 3 ≤ n := by omega
  have ha : 2*a < n := by omega
  have h3 : (3:ℝ) ≤ ((n-2*a : ℕ):ℝ) := by exact_mod_cast hs
  have hw := weight_pos hn ha
  have he : (n:ℝ) = 2*a + ((n-2*a : ℕ):ℝ) := by rw [real_width ha]; ring
  have hS : 0 < tip n a := (tip_screen hn ha).left
  constructor
  · have bound := every_bound hn (show 0 < n-2*a by omega) (by omega)
    apply lt_of_mul_lt_mul_left _ hw.le
    rw [rim_scaled hn ha,rim_scaled hn ha,← real_width ha]
    exact poly_increases (by positivity) h3 he hS (tip_lt hn hs) bound.1 bound.2.1
  · apply lt_of_mul_lt_mul_left _ hw.le
    rw [rim_scaled hn ha,mul_zero,← real_width ha]
    exact poly_below (by positivity) h3 he (profile_lower (room_large hn) (by omega))

lemma rim_factor (hs : 3 ≤ n-2*a) (K : ℝ) :
    rim n K a = (rim n 1 a - rim n 0 a)*(K-threshold n a) := by
  have hp := sub_pos.mpr (rim_signs hs).1
  rw [rim_affine (by omega : 3 ≤ n) (by omega : 2*a < n) K,
      threshold,ite_eq_right (by omega),mul_sub,mul_div_cancel₀ _ hp.ne']
  ring

lemma threshold_gt (hs : 3 ≤ n-2*a) :
    floorMass (n-2*a) < threshold n a := by
  have h := rim_signs hs
  have e := h.2
  rw [rim_factor hs] at e
  exact sub_neg.mp (neg_of_mul_neg_right e (sub_nonneg.mpr h.1.le))

lemma threshold_zero (hs : n-2*a ≤ 2) : threshold n a = 0 := ite_eq_left hs

/- III. A zero rim forces every more distant trial to fail. -/

lemma mass_floor_pos (hs : 3 ≤ s) : 0 < floorMass s := by
  have : (3:ℝ) ≤ s := by exact_mod_cast hs
  unfold floorMass
  linarith

lemma threshold_pos (hs : 3 ≤ n-2*a) : 0 < threshold n a :=
  (mass_floor_pos hs).trans (threshold_gt hs)

lemma zero_cost_pos (hs : 3 ≤ n-2*a) (hp : 0 < a) (hK : 0 < K)
    (hz : rim n K a = 0) : 0 < cost n K a := by
  have hn : 3 ≤ n := by omega
  have ha : 2*a < n := by omega
  have hS : 0 < tip n a := (tip_screen hn ha).left
  have h1 := tip_lt hn hs
  have hb := base_pos n hK
  have hA := alpha_pos hn
  have h0 : 0 < (a:ℝ) := by positivity
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast hp
  by_contra! h
  have hq : gap n K a ≤ 0 := by
    by_contra! bad
    have hv : 0 ≤ (a:ℝ)*(a-1:ℝ)*base n K := by
      exact mul_nonneg (mul_nonneg h0.le (sub_nonneg.mpr ha1)) hb.le
    unfold cost at h
    linarith only [h,hv,mul_pos h0 bad]
  have hx : loss n K a ≤ 0 := by
    rw [loss,hz,mul_zero,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg h hA.le
  linarith only [rim_eq hn ha K,hz,hb,mul_nonpos_of_nonpos_of_nonneg hq hS.le,
    mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr h1).le hx]

lemma outward (hs : 3 ≤ n-2*a) (hp : 0 < a) (hK : 0 < K) (hz : rim n K a = 0) :
    rim n K (a-1) < 0 := by
  have hn : 3 ≤ n := by omega
  have ha : 2*a < n := by omega
  have hS : 0 < tip n a := (tip_screen hn ha).left
  have hA := alpha_pos hn
  have hc := zero_cost_pos hs hp hK hz
  have h0 : 0 < (a:ℝ) := by positivity
  have hi : alpha n * (base n K - gap n K a*tip n a) < gap n K a + cost n K (a-1) := by
    have e := rim_eq hn ha K
    rw [hz,loss,hz,mul_zero,sub_zero] at e
    have v : alpha n * (base n K - gap n K a*tip n a) = (1-tip n a)*cost n K a := by
      rw [show base n K - gap n K a * tip n a =
        (1-tip n a)*(cost n K a/alpha n) by linarith only [e]]
      field_simp
    rw [v]
    apply lt_of_mul_lt_mul_left _ h0.le
    linarith only [previous_cost hp n K,hc,mul_pos (mul_pos h0 hS) hc]
  rw [rim, div_lt_iff₀ (denom hn (by omega : 2*(a-1) < n)), zero_mul,
    previous_gap hp, previous_tip ha hp]
  let D := alpha n + 1 + alpha n*tip n a
  have hd : 0 < D := by unfold D; positivity
  apply lt_of_mul_lt_mul_right _ hd.le
  rw [zero_mul]
  have e : (base n K - (gap n K a+base n K)*(1-shrink (alpha n) (tip n a)) -
      (1-(1-shrink (alpha n) (tip n a)))*cost n K (a-1)/alpha n)*D =
      alpha n * (base n K - gap n K a * tip n a) - (gap n K a+cost n K (a-1)) := by
    unfold shrink
    change (base n K - (gap n K a+base n K)*(1-alpha n/D) -
      (1-(1-alpha n/D))*cost n K (a-1)/alpha n)*D = _
    field_simp
    unfold D
    ring
  exact e.trans_lt (sub_neg.mpr hi)

lemma negative_iff (hs : 3 ≤ n-2*a) (K : ℝ) :
    rim n K a < 0 ↔ K < threshold n a := by
  rw [rim_factor hs]
  have h := sub_pos.mpr (rim_signs hs).1
  exact ⟨fun t => sub_neg.mp (neg_of_mul_neg_right t h.le),
    fun t => mul_neg_of_pos_of_neg h (sub_neg.mpr t)⟩

lemma positive_iff (hs : 3 ≤ n-2*a) (K : ℝ) :
    0 < rim n K a ↔ threshold n a < K := by
  rw [rim_factor hs, mul_pos_iff_of_pos_left (sub_pos.mpr (rim_signs hs).1),sub_pos]

lemma step_threshold (ha : 2*(a+1) < n) : threshold n (a+1) < threshold n a := by
  have hw : 3 ≤ n-2*a := by omega
  by_cases hs : 3 ≤ n-2*(a+1)
  · have hz : rim n (threshold n (a+1)) (a+1) = 0 := by rw [rim_factor hs,sub_self,mul_zero]
    have h := outward hs (Nat.succ_pos a) (threshold_pos hs) hz
    rw [Nat.add_sub_cancel] at h
    exact (negative_iff hw _).mp h
  · rw [threshold_zero (by omega : n-2*(a+1) ≤ 2)]
    exact threshold_pos hw

lemma earlier (ha : 2*a < n) (hj : j < a) : threshold n a < threshold n j := by
  induction a with
  | zero => omega
  | succ a ih =>
    have h := step_threshold ha
    rcases lt_or_eq_of_le (show j ≤ a by omega) with hj'|rfl
    · exact h.trans (ih (by omega) hj')
    · exact h

lemma at_edge (hn : 3 ≤ n) (ha : 2*a < n) (hK : 0 < K) :
    0 < design n K a a ↔ threshold n a < K := by
  rw [design_edge hn ha]
  by_cases hs : 3 ≤ n-2*a
  · rw [ite_eq_right (by omega)]
    exact positive_iff hs K
  rw [threshold_zero (by omega)]
  rcases (show n-2*a=1 ∨ n-2*a=2 by omega) with h|h
  · rw [ite_eq_left h]
  rw [ite_eq_right (by omega)]
  have hq := budget_core hn ha K
  rw [h,Nat.cast_ofNat] at hq
  rw [rim_eq hn ha,show tip n a=1 by simp [tip,h,profile]]
  simp only [mul_one,sub_self,zero_mul,sub_zero]
  exact iff_of_true (by linarith) hK

lemma threshold_le (hK : 0 < K) (hf : First n K a) : threshold n a ≤ K := by
  by_cases hs : 3 ≤ n-2*a
  · exact le_of_not_gt fun h => hf.2.1.not_gt ((negative_iff hs K).mpr h)
  rw [threshold_zero (by omega)]
  exact hK.le

lemma design_test (hn : 3 ≤ n) (hK : 0 < K) (hf : First n K a) (hi : i < n) :
    0 < design n K a i ↔ threshold n (depth n i) < K := by
  have hd : 2 * depth n i < n := by unfold depth; omega
  have ha := hf.1
  rcases lt_trichotomy (depth n i) a with h|h|h
  · have ht := (negative_iff (show 3 ≤ n-2*depth n i by omega) K).mp (hf.2.2 _ h)
    rw [design_off hi (by unfold depth at h; omega)]
    exact iff_of_false (lt_irrefl _) ht.not_gt
  · rw [h]
    rcases (show i=a ∨ n-1-i=a by unfold depth at h; omega) with h'|h'
    · rw [h']; exact at_edge hn ha hK
    rw [design_symm hn ha K hi,h']
    exact at_edge hn ha hK
  · have ht := (earlier hd h).trans_le (threshold_le hK hf)
    unfold depth at h
    exact iff_of_true (design_strict hn hK hf (by omega) (by omega)) ht

lemma bound {j : ℕ} (hK : 0 < K) (h : threshold n j < K) :
    ((n-2*j : ℕ):ℝ) < 4*K+2 := by
  by_cases hs : 3 ≤ n-2*j
  · have hi := (threshold_gt hs).trans h
    unfold floorMass at hi
    linarith
  · have hl : ((n-2*j : ℕ):ℝ) ≤ 2 := by exact_mod_cast (by omega : n-2*j ≤ 2)
    linarith

lemma minimizes_design {β : ℝ} (hn : 3 ≤ n) (hK : 0 < K) (hb : 0 < β)
    (hf : First n K a) (x : Vec (Fin n)) :
    Minimizes (path n) β K x ↔ x = view n (design n K a) :=
  ((PorePath.solution n hn).2.2.2.2.2.2 K β hK hb).2 a hf |>.2.1 x

/- IV. First-order algebra on a parity class. -/

namespace Expansion

variable {f g : ℕ → ℝ} {v w d e : ℝ}

lemma const (s : ℕ) (x : ℝ) : Expansion s (fun _ => x) x 0 := by
  exact ⟨tendsto_const_nhds,by simp⟩

lemma replace (h : Expansion s f v d) (he : ∀ᶠ a in atTop, f a = g a)
    (hv : v=w) (hd : d=e) : Expansion s g w e := by
  subst w e
  refine ⟨h.1.congr' he,h.2.congr' ?_⟩
  filter_upwards [he] with a ha
  rw [ha]

lemma values (h : Expansion s f v d) (hv : v=w) (hd : d=e) : Expansion s f w e :=
  h.replace (Eventually.of_forall fun _ => rfl) hv hd

lemma add (hf : Expansion s f v d) (hg : Expansion s g w e) :
    Expansion s (fun a => f a+g a) (v+w) (d+e) := by
  refine ⟨hf.1.add hg.1,(hf.2.add hg.2).congr' ?_⟩
  exact Eventually.of_forall fun a => by dsimp; ring

lemma sub (hf : Expansion s f v d) (hg : Expansion s g w e) :
    Expansion s (fun a => f a-g a) (v-w) (d-e) := by
  refine ⟨hf.1.sub hg.1,(hf.2.sub hg.2).congr' ?_⟩
  exact Eventually.of_forall fun a => by dsimp; ring

lemma mul (hf : Expansion s f v d) (hg : Expansion s g w e) :
    Expansion s (fun a => f a*g a) (v*w) (d*w+v*e) := by
  refine ⟨hf.1.mul hg.1,((hf.2.mul hg.1).add (tendsto_const_nhds.mul hg.2)).congr' ?_⟩
  exact Eventually.of_forall fun a => by dsimp; ring

lemma div (hf : Expansion s f v d) (hg : Expansion s g w e) (hw : w ≠ 0) :
    Expansion s (fun a => f a/g a) (v/w) ((d*w-v*e)/(w*w)) := by
  refine ⟨hf.1.div hg.1 hw,(((hf.2.mul tendsto_const_nhds).sub (tendsto_const_nhds.mul hg.2)).div
    (hg.1.mul tendsto_const_nhds) (mul_ne_zero hw hw)).congr' ?_⟩
  filter_upwards [hg.1.eventually_ne hw] with a ha
  dsimp
  field_simp
  ring

end Expansion

open Expansion

def eps (s a : ℕ) : ℝ := 1/(lengthAt s a : ℝ)

lemma large (s : ℕ) : ∀ᶠ a in atTop, 3 ≤ lengthAt s a := by
  filter_upwards [eventually_ge_atTop 2] with a ha
  unfold lengthAt
  omega

lemma eps_exp (s : ℕ) : Expansion s (eps s) 0 1 := by
  have h : Tendsto (lengthAt s) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with a ha
    unfold lengthAt
    omega
  refine ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp h),?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [large s] with a ha
  have hn : (0:ℝ) < lengthAt s a := by positivity
  unfold eps
  field_simp
  ring

lemma length_width (s a : ℕ) : lengthAt s a - 2*a = s := by unfold lengthAt; omega

lemma len_cover (hs : 0 < s) (a : ℕ) : 2*a < lengthAt s a := by unfold lengthAt; omega

lemma quotient_a (s : ℕ) :
    Expansion s (fun a => (a:ℝ)/lengthAt s a) (1/2) (-(s:ℝ)/2) := by
  apply ((const s (1/2)).sub ((const s ((s:ℝ)/2)).mul (eps_exp s))).replace
  · filter_upwards [large s] with a ha
    have hn : (0:ℝ) < lengthAt s a := by positivity
    unfold eps
    field_simp
    unfold lengthAt
    push_cast
    ring
  · ring
  · ring

lemma ratio_exp (s : ℕ) : Expansion s ratio 1 (-2) := by
  have h := quotient_a s
  apply (h.div (h.add (eps_exp s)) (by norm_num)).replace
  · filter_upwards [large s] with a ha
    have hn : (0:ℝ) < lengthAt s a := by positivity
    unfold eps ratio
    rw [← add_div]
    field_simp
  · ring
  · ring

lemma invA_exp (s : ℕ) :
    Expansion s (fun a => 1/alpha (lengthAt s a)) 0 0 := by
  have h := (eps_exp s).mul (eps_exp s)
  apply (((const s 6).mul h).div ((const s 1).sub h) (by norm_num)).replace
  · filter_upwards [large s] with a ha
    have hn : (0:ℝ) < lengthAt s a := by positivity
    unfold eps alpha
    rw [show 1-1/(lengthAt s a:ℝ)*(1/(lengthAt s a:ℝ)) =
      (((lengthAt s a:ℝ)^2-1)/(lengthAt s a:ℝ)^2) by field_simp]
    have hg : (0:ℝ) < (lengthAt s a:ℝ)^2-1 := by
      have : (3:ℝ) ≤ lengthAt s a := by exact_mod_cast ha
      nlinarith
    field_simp
  · norm_num
  · norm_num

lemma base_exp (s : ℕ) (K : ℝ) :
    Expansion s (fun a => base (lengthAt s a) K) 1 (2*K) := by
  apply ((const s 1).add ((const s (2*K)).mul (eps_exp s))).replace
  · exact Eventually.of_forall fun a => by unfold base eps; ring
  · ring
  · ring

lemma gap_exp (hs : 0 < s) (K : ℝ) :
    Expansion s (fun a => gap (lengthAt s a) K a) (((s:ℝ)-K)/2) (s*K) := by
  apply ((const s (1/2)).mul (((const s s).mul (base_exp s K)).sub (const s K))).replace
  · filter_upwards [large s] with a ha
    have h := budget_core ha (len_cover hs a) K
    rw [length_width] at h
    linarith only [h]
  · ring
  · ring

lemma cost_exp (hs : 0 < s) (K : ℝ) :
    Expansion s (fun a => cost (lengthAt s a) K a/alpha (lengthAt s a))
      (1/4) (((s:ℝ)-K-2)/4) := by
  have h := quotient_a s
  have hw := eps_exp s
  have h1 := (((const s 3).mul h).mul hw).mul (gap_exp hs K)
  have h2 := (h.mul (h.sub hw)).mul (base_exp s K)
  apply ((h1.add h2).div ((const s 1).sub (hw.mul hw)) (by norm_num)).replace
  · filter_upwards [large s] with a ha
    have hn : (0:ℝ) < lengthAt s a := by positivity
    unfold eps cost alpha
    rw [show 1-1/(lengthAt s a:ℝ)*(1/(lengthAt s a:ℝ)) =
      (((lengthAt s a:ℝ)^2-1)/(lengthAt s a:ℝ)^2) by field_simp]
    have hg : (0:ℝ) < (lengthAt s a:ℝ)^2-1 := by
      have : (3:ℝ) ≤ lengthAt s a := by exact_mod_cast ha
      nlinarith
    field_simp
    ring
  · ring
  · ring

lemma shrink_exp {m : ℕ} (hm : 0 < m)
    (h : Expansion s (fun a => profile (alpha (lengthAt s a)) m 0) (2/m) 0) :
    Expansion s (fun a => shrink (alpha (lengthAt s a)) (profile (alpha (lengthAt s a)) m 0))
      ((m:ℝ)/(m+2:ℝ)) 0 := by
  have hm0 : 0 < (m:ℝ) := by positivity
  apply ((const s 1).div (((const s 1).add (invA_exp s)).add h) (by positivity)).replace
  · filter_upwards [large s] with a ha
    have hA := alpha_pos ha
    have hS := (screen hA hm).left
    unfold shrink
    rw [show 1+1/alpha (lengthAt s a)+profile (alpha (lengthAt s a)) m 0 =
      (alpha (lengthAt s a)+1+alpha (lengthAt s a)*profile (alpha (lengthAt s a)) m 0) /
      alpha (lengthAt s a) by field_simp]
    field_simp
  · rw [show 1+0+2/(m:ℝ) = ((m:ℝ)+2)/m by field_simp; ring]
    field_simp
  · simp

lemma profile_exp (s : ℕ) {m : ℕ} (hm : 0 < m) (hi : i < m) :
    Expansion s (fun a => profile (alpha (lengthAt s a)) m i) (2/m) 0 := by
  cases m with
  | zero => omega
  | succ m =>
    induction m using Nat.twoStepInduction generalizing i with
    | zero => simpa [profile] using const s 2
    | one => simpa [profile] using const s 1
    | more k ih _ =>
      have h := shrink_exp (Nat.succ_pos k) (ih (by omega) (Nat.succ_pos k))
      have H := (const s 1).sub h
      have hk : 0 < (k.succ:ℝ) := by positivity
      change Expansion s (fun a => profile (alpha (lengthAt s a)) (k.succ+2) i)
        (2/((k.succ+2 : ℕ):ℝ)) 0
      rw [Nat.cast_add,Nat.cast_ofNat]
      by_cases he : i=0 ∨ i=k.succ+1
      · apply H.replace
        · apply Eventually.of_forall
          intro a
          rcases he with rfl|rfl
          · exact (profile_step (Nat.succ_pos k)).1.symm
          · exact (profile_step (Nat.succ_pos k)).2.1.symm
        · field_simp
          ring
        · ring
      · obtain ⟨j,hj,rfl⟩ : ∃ j : ℕ, j<k.succ ∧ i=1+j := ⟨i-1,by omega,by omega⟩
        apply (h.mul (ih (by omega) hj)).replace
        · exact Eventually.of_forall fun a => ((profile_step (Nat.succ_pos k)).2.2 j hj).symm
        · field_simp
        · ring

lemma tip_exp (hs : 0 < s) :
    Expansion s (fun a => tip (lengthAt s a) a) (2/s) 0 := by
  simp only [tip,length_width]
  exact profile_exp s hs hs

lemma rim_exp (hs : 0 < s) (K : ℝ) :
    Expansion s (fun a => rim (lengthAt s a) K a)
      ((4*K-s+2)/8) (-3*K*(s-2:ℝ)/8) := by
  have h := tip_exp hs
  have t := (const s 1).sub h
  have u := (base_exp s K).sub ((gap_exp hs K).mul h)
  have v := (const s 1).sub ((ratio_exp s).mul t)
  have hs0 : 0 < (s:ℝ) := by positivity
  have he : 1-1*(1-2/(s:ℝ))=2/s := by ring
  apply ((u.sub (t.mul (cost_exp hs K))).div v (by rw [he]; positivity)).replace
  · apply Eventually.of_forall
    intro a
    unfold rim
    rw [mul_div_assoc]
  · rw [he]; field_simp; ring
  · rw [he]; field_simp; ring

lemma loss_exp (hs : 0 < s) (K : ℝ) :
    Expansion s (fun a => loss (lengthAt s a) K a)
      (((s:ℝ)-4*K)/8) (3*K*s/8) := by
  exact ((cost_exp hs K).sub ((ratio_exp s).mul (rim_exp hs K))).values (by ring) (by ring)

lemma threshold_exp (hs : 3 ≤ s) :
    Expansion s (fun a => threshold (lengthAt s a) a)
      (floorMass s) (3*(floorMass s)^2) := by
  have hs0 : 0 < s := by omega
  have h0 := rim_exp hs0 0
  have h1 := rim_exp hs0 1
  apply (((const s 0).sub h0).div (h1.sub h0) (by linarith)).replace
  · apply Eventually.of_forall
    intro a
    rw [threshold,length_width,ite_eq_right (by omega),zero_sub]
  · unfold floorMass
    rw [show (4*1-(s:ℝ)+2)/8-(4*0-(s:ℝ)+2)/8=1/2 by ring]
    ring
  · unfold floorMass
    rw [show (4*1-(s:ℝ)+2)/8-(4*0-(s:ℝ)+2)/8=1/2 by ring]
    ring

/- V. Localization, including exact equality at the limiting budget. -/

lemma site_exp (hs : 0 < s) (K : ℝ) (hj : j < s) :
    Expansion s (fun a => design (lengthAt s a) K a (a+j))
      (plateau s K j) (correction s K j) := by
  by_cases h1 : s=1
  · subst s
    have hj0 : j=0 := by omega
    subst j
    apply (const 1 K).replace
    · filter_upwards [large 1] with a ha
      rw [Nat.add_zero,design_edge ha (len_cover hs a),length_width,ite_eq_left rfl]
    · simp [plateau]
    · simp [correction]
  by_cases he : j=0 ∨ j+1=s
  · apply (rim_exp hs K).replace
    · filter_upwards [large s] with a ha
      rw [← show design (lengthAt s a) K a a = rim (lengthAt s a) K a by
        rw [design_edge ha (len_cover hs a),length_width,ite_eq_right h1]]
      rcases he with rfl|hj'
      · rfl
      rw [design_symm ha (len_cover hs a) K (by unfold lengthAt; omega : a+j < lengthAt s a),
        show lengthAt s a - 1 - (a+j) = a by unfold lengthAt; omega]
    · simp [plateau,h1,he]
    · simp [correction,h1,he]
  · have hE : ends s j = 0 := by
      simp [ends,spike,show j ≠ 0 by omega,show j ≠ s-1 by omega]
    have hs0 : 0 < (s:ℝ) := by positivity
    have hp := ((gap_exp hs K).sub (loss_exp hs K)).mul (profile_exp s hs hj)
    apply ((base_exp s K).sub hp).replace
    · apply Eventually.of_forall
      intro a
      rw [design_inside (len_cover hs a) K (by rw [length_width]; exact hj : j < lengthAt s a - 2*a),
        core,length_width,hE,mul_zero,sub_zero]
    · rw [plateau,ite_eq_right h1,ite_eq_right he]
      field_simp
      ring
    · rw [correction,ite_eq_right h1,ite_eq_right he]
      field_simp
      ring

lemma active_event (hs : 0 < s) (hK : 0 < K) (hl : floorMass s < K) :
    ∀ᶠ a in atTop, threshold (lengthAt s a) a < K := by
  by_cases h3 : 3 ≤ s
  · exact (threshold_exp h3).1.eventually (gt_mem_nhds hl)
  · apply Eventually.of_forall
    intro a
    rw [threshold_zero (by rw [length_width]; omega)]
    exact hK

lemma trial_first (hn : 3 ≤ n) (ha : 2*a < n) (hK : 0 < K)
    (ht : threshold n a < K) (hu : 4*K ≤ ((n-2*a : ℕ):ℝ)) :
    First n K a := by
  refine ⟨ha,?_,?_⟩
  · by_cases hs : 3 ≤ n-2*a
    · exact ((positive_iff hs K).mpr ht).le
    · exact innermost hn hK ha (by omega)
  · intro j hj
    have hjw : 3 ≤ n-2*j := by omega
    have hw : ((n-2*a : ℕ):ℝ)+2 ≤ ((n-2*j : ℕ):ℝ) := by
      exact_mod_cast (show n-2*a+2 ≤ n-2*j by omega)
    apply (negative_iff hjw K).mpr
    exact lt_of_le_of_lt (by unfold floorMass; linarith) (threshold_gt hjw)

lemma support_test (hn : 3 ≤ n) (hK : 0 < K) (hf : First n K a)
    (ht : threshold n a < K) (hi : i < n) :
    0 < design n K a i ↔ a ≤ i ∧ i < n-a := by
  constructor
  · intro h
    by_contra bad
    rw [design_off hi (by omega : i < a ∨ n-1-i < a)] at h
    exact lt_irrefl _ h
  · intro h
    rw [design_test hn hK hf hi]
    have hd : a ≤ depth n i := by unfold depth; omega
    rcases hd.eq_or_lt with e | g
    · rw [← e]
      exact ht
    · exact (earlier (by unfold depth; omega : 2*depth n i < n) g).trans ht

theorem solution : PoreLimitTarget := by
  refine ⟨?_,fun _ hs => threshold_exp hs,?_⟩
  · intro n hn
    refine ⟨fun _ _ => ⟨threshold_zero,threshold_gt⟩, fun _ ha => step_threshold ha,?_⟩
    intro K β hK hb x hx i
    obtain ⟨a,hf,_⟩ := choose_interval hn hK
    rw [(minimizes_design hn hK hb hf x).mp hx]
    have hr := design_test hn hK hf i.isLt
    exact ⟨hr,fun h => bound hK (hr.mp h)⟩
  · intro s hs K hK hl hu
    refine ⟨?_,fun _ hj => site_exp hs K hj⟩
    filter_upwards [large s,active_event hs hK hl] with a ha ht
    have hf := trial_first ha (len_cover hs a) hK ht (by rw [length_width]; exact hu)
    refine ⟨hf,fun _ hb => ⟨minimizes_design ha hK hb hf,?_⟩⟩
    intro i hi
    rw [support_test ha hK hf ht hi,show lengthAt s a - a = a+s by unfold lengthAt; omega]

end
end PoreLimit
