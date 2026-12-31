module

public import BoundaryBands.Target
import Mathlib.Tactic

@[expose] public section

namespace BoundaryBands

noncomputable section
open PoreCriterion Finset

variable {n : ℕ} {g : Grid n} {K B C : ℝ} {x y v : Row n}
  {F : Row n → ℝ} {p : Row n → Row n} {a b i j k u w : Fin n}

/- I. Existence and first variation on a moment slice. -/

lemma compact_slice (g : Grid n) (K B : ℝ) : IsCompact {x | Feasible g K B x} := by
  have e : {x | Feasible g K B x} = {x : Row n | Mass x K} ∩
      ({x : Row n | ∀ i, i < g.lo → x i = 0} ∩ {x | pair g.T x = B}) := by
    ext z
    exact and_assoc
  rw [e]
  apply (mass_compact (Fin n) K).inter_right
  apply IsClosed.inter
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by unfold pair; fun_prop) continuous_const

lemma attain (h : Law g F p) (hex : ∃ x, Feasible g K B x) : ∃ x, Best g F K B x := by
  obtain ⟨x,hx,hm⟩ := (compact_slice g K B).exists_isMinOn hex h.cont.continuousOn
  exact ⟨x,hx,fun _ hy => hm hy⟩

lemma radial (hx : ∀ i, 0 ≤ x i) (hv : ∀ i, x i = 0 → 0 ≤ v i) (s : Finset (Fin n)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → ∀ i ∈ s, 0 ≤ changeAt x v t i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨δ,hδ,he⟩ := ih
    have hi : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → 0 ≤ changeAt x v t i := by
      by_cases h : 0 ≤ v i
      · exact ⟨1,one_pos,fun t ht _ => add_nonneg (hx i) (mul_nonneg ht.le h)⟩
      have h' : 0 < -v i := neg_pos.mpr (lt_of_not_ge h)
      have h0 : 0 < x i := (hx i).lt_of_ne (fun e => h (hv i e.symm))
      refine ⟨x i/(-v i),div_pos h0 h',?_⟩
      intro t ht ht'
      rw [lt_div_iff₀ h'] at ht'
      unfold changeAt
      linarith
    obtain ⟨ε,hε,hv'⟩ := hi
    refine ⟨min δ ε,lt_min hδ hε,?_⟩
    intro t ht ht' j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hv' t ht (lt_min_iff.mp ht').2
    · exact he t ht (lt_min_iff.mp ht').1 j hj

lemma first_order (h : Law g F p) (hx : Best g F K B x)
    (hv : ∀ i, x i = 0 → 0 ≤ v i) (hf : ∀ i, i < g.lo → v i = 0)
    (hm : ∑ i, v i = 0) (ht : pair g.T v = 0) : 0 ≤ pair (p x) v := by
  obtain ⟨δ,hδ,ha⟩ := radial hx.1.1.1.1 hv univ
  obtain ⟨q,hq⟩ := h.variation x v
  by_contra! hd
  have hp : 0 < |q|+1 := by positivity
  obtain ⟨t,ht0,hd'⟩ := exists_between
    (lt_min hδ (div_pos (neg_pos.mpr hd) hp))
  obtain ⟨ht1,ht2⟩ := lt_min_iff.mp hd'
  have he : Feasible g K B (changeAt x v t) := by
    refine ⟨⟨⟨fun i => ha t ht0 ht1 i (mem_univ _),?_⟩,?_⟩,?_⟩
    · unfold changeAt
      rw [sum_add_distrib, ← mul_sum, hx.1.1.1.2, hm, mul_zero, add_zero]
    · intro i hi
      simp [changeAt,hf i hi,hx.1.1.2 i hi]
    · change ∑ i, g.T i * (x i+t*v i) = B
      simp_rw [mul_add, mul_left_comm (g.T _) t]
      rw [sum_add_distrib,← mul_sum]
      change pair g.T x + t * pair g.T v = B
      rw [ht,hx.1.2,mul_zero,add_zero]
  have hbest := hx.2 _ he
  rw [hq] at hbest
  have hlt : pair (p x) v + t*q < 0 := by
    rw [lt_div_iff₀ hp] at ht2
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self q) ht0.le]
  linarith only [hbest,mul_neg_of_pos_of_neg ht0 hlt]

/-- A transfer supported on a triple, preserving both equalities. -/
def transfer (g : Grid n) (i j k : Fin n) (r : ℝ) : Row n := fun l =>
  (if l = i then r*(g.T k-g.T j) else 0) -
  (if l = j then r*(g.T k-g.T i) else 0) +
  (if l = k then r*(g.T j-g.T i) else 0)

lemma pair_transfer (g : Grid n) (i j k : Fin n) (r : ℝ) (f : Row n) :
    pair f (transfer g i j k r) =
      r*((f k-f j)*(g.T j-g.T i) - (f j-f i)*(g.T k-g.T j)) := by
  unfold pair transfer
  simp only [mul_add,mul_sub,mul_ite,mul_zero,sum_add_distrib,sum_sub_distrib,
    Fintype.sum_ite_eq']
  ring

lemma variation_sign (h : Law g F p) (hx : Best g F K B x)
    (hi : g.lo ≤ i) (hij : i < j) (hjk : j < k)
    (r : ℝ) (hv : ∀ l, x l = 0 → 0 ≤ transfer g i j k r l) :
    0 ≤ r*(sec g (p x) j k - sec g (p x) i j) := by
  have hf : ∀ l, l < g.lo → transfer g i j k r l = 0 := by
    intro l hl
    simp [transfer,show l ≠ i by omega,show l ≠ j by omega,show l ≠ k by omega]
  have hm : ∑ l, transfer g i j k r l = 0 := by
    simp only [transfer,sum_add_distrib,sum_sub_distrib,Fintype.sum_ite_eq']
    ring
  have ht : pair g.T (transfer g i j k r) = 0 := by rw [pair_transfer]; ring
  have he := first_order h hx hv hf hm ht
  rw [pair_transfer] at he
  have u := sub_pos.mpr (h.inc hij)
  have v := sub_pos.mpr (h.inc hjk)
  apply nonneg_of_mul_nonneg_left _ (mul_pos u v)
  unfold sec
  field_simp
  linarith only [he]

lemma expand (h : Law g F p) (hx : Best g F K B x)
    (hi : g.lo ≤ i) (hij : i < j) (hjk : j < k) (hj : 0 < x j) :
    sec g (p x) i j ≤ sec g (p x) j k := by
  have e := variation_sign h hx hi hij hjk 1
  rw [one_mul,sub_nonneg] at e
  apply e
  intro l hl
  have hne : l ≠ j := by rintro rfl; exact hj.ne' hl
  rw [transfer,ite_eq_right hne,sub_zero]
  exact add_nonneg (ite_nonneg (mul_nonneg zero_le_one (sub_nonneg.mpr (h.inc hjk).le)) le_rfl)
    (ite_nonneg (mul_nonneg zero_le_one (sub_nonneg.mpr (h.inc hij).le)) le_rfl)

lemma contract (h : Law g F p) (hx : Best g F K B x)
    (hi : g.lo ≤ i) (hij : i < j) (hjk : j < k) (hi' : 0 < x i) (hk' : 0 < x k) :
    sec g (p x) j k ≤ sec g (p x) i j := by
  have e := variation_sign h hx hi hij hjk (-1)
  have hdir : ∀ l, x l = 0 → 0 ≤ transfer g i j k (-1) l := by
    intro l hl
    have h1 : l ≠ i := by rintro rfl; exact hi'.ne' hl
    have h2 : l ≠ k := by rintro rfl; exact hk'.ne' hl
    rw [transfer,ite_eq_right h1,ite_eq_right h2,add_zero]
    split
    · linarith [h.inc (hij.trans hjk)]
    · simp
  linarith only [e hdir]

lemma lower_allowed (hx : Allowed g K x) (hp : 0 < x i) : g.lo ≤ i :=
  le_of_not_gt fun h => hp.ne' (hx.2 i h)

lemma tail_nn (h : Law g F p) (hi : Internal g i) (hx : ∀ j, i < j → 0 ≤ x j) :
    0 ≤ tail g x i := by
  apply sum_nonneg
  intro j _
  split
  · exact mul_nonneg (h.nn i hi j ‹_›) (hx j ‹_›)
  · exact le_rfl

lemma hole (h : Law g F p) (hx : Allowed g K x) (hi : Internal g i) (he : x i = 0) :
    0 < jump g x i := by
  rw [jump,he,mul_zero,sub_zero]
  exact add_pos_of_pos_of_nonneg (h.pos i hi).1 (tail_nn h hi (fun j _ => hx.1.1 j))

lemma neighbors (hj : Internal g j) :
    ∃ i k : Fin n, g.lo ≤ i ∧ i.val+1=j.val ∧ j.val+1=k.val := by
  obtain ⟨h1,h2⟩ := hj
  exact ⟨⟨j.val-1,by omega⟩,⟨j.val+1,h2⟩,by change g.lo.val ≤ j.val-1; omega,by change j.val-1+1=j.val; omega,rfl⟩

lemma nonneg_jump (h : Law g F p) (hx : Best g F K B x) (hj : Internal g j) :
    0 ≤ jump g x j := by
  rcases (hx.1.1.1.1 j).eq_or_lt with e|hp
  · exact (hole h hx.1.1 hj e.symm).le
  obtain ⟨i,k,hi,he,he'⟩ := neighbors hj
  rw [← h.slopes x i j k hi he he']
  exact sub_nonneg.mpr (expand h hx hi (by omega) (by omega) hp)

lemma step (h : Law g F p) (hx : Best g F K B x) (hi : g.lo ≤ i)
    (e : i.val+1=j.val) (e' : j.val+1=k.val) :
    sec g (p x) i j ≤ sec g (p x) j k :=
  sub_nonneg.mp ((h.slopes x i j k hi e e').symm ▸
    nonneg_jump h hx (show Internal g j from ⟨by omega,by omega⟩) :
    0 ≤ sec g (p x) j k - sec g (p x) i j)

lemma split_sec (h : Law g F p) (f : Row n) (hi : i < j) (hj : j < k)
    (he : sec g f i j ≤ sec g f j k) :
    sec g f i j ≤ sec g f i k ∧ sec g f i k ≤ sec g f j k := by
  have h1 := sub_pos.mpr (h.inc hi)
  have h2 := sub_pos.mpr (h.inc hj)
  have h3 := sub_pos.mpr (h.inc (hi.trans hj))
  unfold sec at *
  rw [div_le_div_iff₀ h1 h2] at he
  rw [div_le_div_iff₀ h1 h3,div_le_div_iff₀ h3 h2]
  constructor <;> linarith only [he]

lemma bound_left {i j : Fin n} (h : Law g F p) (hx : Best g F K B x)
    (ha : g.lo ≤ a) (hj : a < j) (e : i.val+1=j.val) :
    sec g (p x) a j ≤ sec g (p x) i j := by
  by_cases he : a = i
  · rw [he]
  have hai : a < i := by omega
  let l : Fin n := ⟨i.val-1,by omega⟩
  have hl : l.val+1=i.val := by unfold l; simp; omega
  have hle := (bound_left (i:=l) (j:=i) h hx ha hai hl).trans (step (i:=l) (j:=i) (k:=j) h hx (by omega) hl e)
  exact (split_sec h (p x) hai (by omega : i < j) hle).2
termination_by j.val

lemma bound_right {j k : Fin n} (h : Law g F p) (hx : Best g F K B x)
    (hj : g.lo ≤ j) (hb : j < b) (e : j.val+1=k.val) :
    sec g (p x) j k ≤ sec g (p x) j b := by
  by_cases he : k = b
  · rw [he]
  have hkb : k < b := by omega
  let l : Fin n := ⟨k.val+1,by omega⟩
  have hl : k.val+1=l.val := rfl
  have hle := (step h hx hj e hl).trans (bound_right (j:=k) (k:=l) h hx (by omega) hkb hl)
  exact (split_sec h (p x) (by omega : j < k) hkb hle).1
termination_by n-j.val

lemma necessary (h : Law g F p) (hx : Best g F K B x) : Band g x := by
  intro j hj
  have hn := nonneg_jump h hx hj
  refine ⟨hn,?_⟩
  rintro ⟨a,b,ha,hb,ha',hb'⟩
  obtain ⟨i,k,hi,e,e'⟩ := neighbors hj
  have hl := lower_allowed hx.1.1 ha'
  have hr := (bound_right h hx hj.1.le hb e').trans
    ((contract h hx hl ha hb ha' hb').trans (bound_left h hx hl ha e))
  exact le_antisymm ((h.slopes x i j k hi e e').symm.trans_le (sub_nonpos.mpr hr)) hn

/- II. A comparison argument from the last difference. -/

lemma tail_mono (h : Law g F p) (hi : Internal g i) (hm : ∀ j, i < j → x j ≤ y j) :
    tail g x i ≤ tail g y i := by
  apply sum_le_sum
  intro j _
  split
  · exact mul_le_mul_of_nonneg_left (hm j ‹_›) (h.nn i hi j ‹_›)
  · exact le_rfl

lemma jump_strict (h : Law g F p) (hi : Internal g i)
    (he : y i < x i) (hm : ∀ j, i < j → x j ≤ y j) : jump g x i < jump g y i := by
  unfold jump
  exact add_lt_add_of_lt_of_le (sub_lt_sub_left (mul_lt_mul_of_pos_left he
    (h.pos i hi).2) _) (tail_mono h hi hm)

lemma pos_both (hx : Mass x K) (hy : Mass y K) (hi : x i < y i) : ∃ j, y j < x j := by
  by_contra! h
  have hh := sum_lt_sum (s:=univ) (fun j _ => h j) ⟨i,mem_univ _,hi⟩
  exact hh.ne (hx.2.trans hy.2.symm)

lemma contrast_identity (T : Row n) (hx : Mass x K) (t : ℝ) :
    ∑ i, (T i - t)*x i = pair T x - t*K := by
  simp only [sub_mul,sum_sub_distrib,← mul_sum,hx.2,pair]

lemma compare_at (h : Law g F p) (hx : Allowed g K x) (hy : Allowed g K y)
    (bx : Band g x) (by' : Band g y) (he : x i < y i) (hi : ∀ j, i < j → x j = y j) :
    pair g.T x < pair g.T y ∧ Ordered x y := by
  let S := univ.filter (fun j => y j < x j)
  have hs : S.Nonempty := by
    obtain ⟨j,hj⟩ := pos_both hx.1 hy.1 he
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let b := S.max' hs
  have hb : y b < x b := (mem_filter.mp (S.max'_mem hs)).2
  have hbi : b < i := by
    rcases lt_trichotomy b i with hlt|e|hgt
    · exact hlt
    · rw [e] at hb; exact (hb.asymm he).elim
    · exact (hb.ne' (hi b hgt)).elim
  have hright (j : Fin n) (h : b < j) : x j ≤ y j := by
    by_contra! hf
    exact h.not_ge (S.le_max' j (mem_filter.mpr ⟨mem_univ _,hf⟩))
  have hleft (j : Fin n) (hj : j < b) : y j = 0 := by
    by_contra hf
    have hj' : 0 < y j := (hy.1.1 j).lt_of_ne (Ne.symm hf)
    have hlo := lower_allowed hy hj'
    have hint : Internal g b := ⟨hlo.trans_lt hj,by omega⟩
    have hc : Straddles y b := ⟨j,i,hj,hbi,hj',lt_of_le_of_lt (hx.1.1 i) he⟩
    exact ((bx b hint).1.trans_lt (jump_strict h hint hb hright)).ne' ((by' b hint).2 hc)
  have hweak (j : Fin n) (hj : j ≤ b) : y j ≤ x j := by
    rcases hj.eq_or_lt with e|e
    · rw [e]; exact hb.le
    · rw [hleft j e]; exact hx.1.1 j
  constructor
  · have hle (j : Fin n) : (g.T j-g.T b)*x j ≤ (g.T j-g.T b)*y j := by
      rcases le_or_gt j b with hj|hj
      · exact mul_le_mul_of_nonpos_left (hweak j hj) (sub_nonpos.mpr (h.inc.monotone hj))
      · exact mul_le_mul_of_nonneg_left (hright j hj) (sub_nonneg.mpr (h.inc hj).le)
    have hl := sum_lt_sum (s:=univ) (fun j _ => hle j)
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left he (sub_pos.mpr (h.inc hbi))⟩
    rw [contrast_identity g.T hx.1,contrast_identity g.T hy.1] at hl
    linarith only [hl]
  · intro j k hjk hj
    exact hright k ((lt_of_not_ge fun e => hj.not_ge (hweak j e)).trans hjk)

lemma alternative (h : Law g F p) (hx : Allowed g K x) (hy : Allowed g K y)
    (bx : Band g x) (by' : Band g y) (hne : x ≠ y) :
    (pair g.T x < pair g.T y ∧ Ordered x y) ∨ (pair g.T y < pair g.T x ∧ Ordered y x) := by
  let S := univ.filter (fun i => x i ≠ y i)
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := S.max' hs
  have he : x i ≠ y i := (mem_filter.mp (S.max'_mem hs)).2
  have hi (j) (hj : i < j) : x j = y j := by
    by_contra hne
    exact hj.not_ge (S.le_max' j (mem_filter.mpr ⟨mem_univ _,hne⟩))
  rcases he.lt_or_gt with hl|hl
  · exact .inl (compare_at h hx hy bx by' hl hi)
  · exact .inr (compare_at h hy hx by' bx hl (fun j hj => (hi j hj).symm))

lemma band_unique (h : Law g F p) (hx : Feasible g K B x) (hy : Feasible g K B y)
    (bx : Band g x) (by' : Band g y) : x = y := by
  by_contra e
  have hh := alternative h hx.1 hy.1 bx by' e
  rw [hx.2,hy.2] at hh
  simp at hh

lemma criterion (h : Law g F p) (x : Row n) :
    Best g F K B x ↔ Feasible g K B x ∧ Band g x := by
  refine ⟨fun hx => ⟨hx.1,necessary h hx⟩,?_⟩
  rintro ⟨hx,bx⟩
  obtain ⟨y,hy⟩ := attain h ⟨x,hx⟩
  rwa [band_unique h hx hy.1 bx (necessary h hy)]

lemma unique (h : Law g F p) (hf : ∃ x, Feasible g K B x) : ∃! x, Best g F K B x := by
  obtain ⟨x,hx⟩ := attain h hf
  exact ⟨x,hx,fun _ hy => band_unique h hy.1 hx.1 (necessary h hy) (necessary h hx)⟩

lemma ordered (h : Law g F p) (hx : Best g F K B x) (hy : Best g F K C y)
    (he : B < C) : Ordered x y := by
  have hf : x ≠ y := by
    rintro rfl
    exact he.ne (hx.1.2.symm.trans hy.1.2)
  have hh := alternative h hx.1.1 hy.1.1 (necessary h hx) (necessary h hy) hf
  rw [hx.1.2,hy.1.2] at hh
  exact (hh.resolve_right fun h' => he.asymm h'.1).2

lemma ordered_blocks (hx : Allowed g K x) (hy : Allowed g K y) (ho : Ordered x y)
    (bx : Block x a b) (by' : Block y u w) : a ≤ u ∧ b ≤ w := by
  constructor
  · by_contra! h
    have he := (by'.2 u).mpr ⟨le_rfl,by'.1⟩
    have hn : x u < y u := lt_of_le_of_lt
      (le_of_not_gt fun hp => h.not_ge ((bx.2 u).mp hp).1) he
    obtain ⟨j,hj⟩ := pos_both hx.1 hy.1 hn
    have hu := h.trans_le ((bx.2 j).mp (lt_of_le_of_lt (hy.1.1 j) hj)).1
    exact hj.not_ge (ho u j hu hn)
  · by_contra! h
    have he := (bx.2 b).mpr ⟨bx.1,le_rfl⟩
    have hn : y b < x b := lt_of_le_of_lt
      (le_of_not_gt fun hp => h.not_ge ((by'.2 b).mp hp).2) he
    obtain ⟨j,hj⟩ := pos_both hy.1 hx.1 hn
    have hjb := ((by'.2 j).mp (lt_of_le_of_lt (hx.1.1 j) hj)).2.trans_lt h
    exact hn.not_ge (ho j b hjb hj)

lemma no_holes (h : Law g F p) (hK : 0 < K) (hx : Allowed g K x) (bx : Band g x) :
    ∃ a b, g.lo ≤ a ∧ Block x a b := by
  let S := univ.filter fun i => 0 < x i
  have hs : S.Nonempty := by
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero (hx.1.2.trans_ne hK.ne')
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,(hx.1.1 j).lt_of_ne (Ne.symm hj)⟩⟩
  let a := S.min' hs
  let b := S.max' hs
  have ha : 0 < x a := (mem_filter.mp (S.min'_mem hs)).2
  have hb : 0 < x b := (mem_filter.mp (S.max'_mem hs)).2
  have hl := lower_allowed hx ha
  refine ⟨a,b,hl,S.min'_le _ (S.max'_mem hs),?_⟩
  intro i
  constructor
  · intro hi
    have he : i ∈ S := mem_filter.mpr ⟨mem_univ _,hi⟩
    exact ⟨S.min'_le _ he,S.le_max' _ he⟩
  · rintro ⟨h1,h2⟩
    rcases h1.eq_or_lt with he|he
    · rwa [← he]
    rcases h2.eq_or_lt with hf|hf
    · rwa [hf]
    have hi : Internal g i := ⟨hl.trans_lt he,by omega⟩
    have hz := (bx i hi).2 ⟨a,b,he,hf,ha,hb⟩
    exact (hx.1.1 i).lt_of_ne fun e => (hole h hx hi e.symm).ne' hz

/- III. Inverting the triangular recurrence. -/

lemma above_zero (hx : Allowed g K x) (hb : Block x a b) (hi : b < i) : x i = 0 :=
  le_antisymm (le_of_not_gt fun hp => hi.not_ge ((hb.2 i).mp hp).2) (hx.1.1 i)

lemma below_zero (hx : Allowed g K x) (hb : Block x a b) (hi : i < a) : x i = 0 :=
  le_antisymm (le_of_not_gt fun hp => hi.not_ge ((hb.2 i).mp hp).1) (hx.1.1 i)

lemma inside_zero (hx : Allowed g K x) (hb : Block x a b) (bx : Band g x)
    (hl : a < i) (hr : i < b) : jump g x i = 0 := by
  have ha := (hb.2 a).mpr ⟨le_rfl,hb.1⟩
  have hi : Internal g i := ⟨(lower_allowed hx ha).trans_lt hl,by omega⟩
  exact (bx i hi).2 ⟨a,b,hl,hr,ha,(hb.2 b).mpr ⟨hb.1,le_rfl⟩⟩

lemma rec_nn (h : Law g F p) (b : Fin n) (d : ℕ) :
    ∀ i, g.lo < i → 0 ≤ backward g b 0 1 d i := by
  induction d with
  | zero => intro i _; simp [backward]
  | succ d ih =>
    intro i hi
    simp only [backward]
    by_cases he : i = b
    · rw [ite_eq_left he]; exact zero_le_one
    rw [ite_eq_right he,zero_mul,zero_add]
    split
    · have hint : Internal g i := ⟨hi,by omega⟩
      exact div_nonneg (tail_nn h hint (fun j hj => ih j (hi.trans hj))) (h.pos i hint).2.le
    · exact le_rfl

lemma denom_pos (h : Law g F p) (ha : g.lo ≤ a) (hb : a < b) : 0 < denominator g a b := by
  have he : backward g b 0 1 n b = 1 := by
    cases n with
    | zero => exact Fin.elim0 b
    | succ n => simp [backward]
  unfold denominator excess
  apply sum_pos'
  · intro i _
    split
    · exact mul_nonneg (sub_nonneg.mpr (h.inc ‹a < i›).le)
        (rec_nn h b n i (ha.trans_lt ‹a < i›))
    · exact le_rfl
  · exact ⟨b,mem_univ _,by rw [ite_eq_left hb,he,mul_one]; exact sub_pos.mpr (h.inc hb)⟩

lemma tail_linear (v w : Row n) (r : ℝ) (he : ∀ j, i < j → x j = v j + r*w j) :
    tail g x i = tail g v i + r*tail g w i := by
  unfold tail
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split
  · rw [he _ ‹_›]; ring
  · ring

lemma invert_tail (h : Law g F p) (hx : Allowed g K x) (hb : Block x a b) (bx : Band g x)
    (d : ℕ) : ∀ i : Fin n, a < i → n ≤ i.val+d →
      x i = backward g b 1 0 d i + x b * backward g b 0 1 d i := by
  induction d with
  | zero => intro i _ hi; omega
  | succ d ih =>
    intro i hi hid
    simp only [backward]
    by_cases he : i = b
    · rw [ite_eq_left he,ite_eq_left he,he]; ring
    rw [ite_eq_right he,ite_eq_right he]
    by_cases hl : i < b
    · rw [ite_eq_left hl,ite_eq_left hl]
      have hz := inside_zero hx hb bx hi hl
      have hint : Internal g i := ⟨(lower_allowed hx ((hb.2 a).mpr ⟨le_rfl,hb.1⟩)).trans_lt hi,by omega⟩
      have hd := (h.pos i hint).2
      have ht : tail g x i = tail g (backward g b 1 0 d) i +
          x b * tail g (backward g b 0 1 d) i :=
        tail_linear _ _ _ fun j hj => ih j (hi.trans hj) (by omega)
      unfold jump at hz
      rw [ht] at hz
      field_simp
      linarith only [hz]
    · rw [ite_eq_right hl,ite_eq_right hl,above_zero hx hb (by omega)]
      ring

lemma excess_eq (hx : Feasible g K B x) (hb : Block x a b) :
    excess g a x = B - g.T a*K := by
  rw [← hx.2,← contrast_identity g.T hx.1.1]
  unfold excess
  refine sum_congr rfl ?_
  intro i _
  rcases lt_trichotomy a i with hi|hi|hi
  · rw [ite_eq_left hi]
  · simp [hi]
  · simp [below_zero hx.1 hb hi]

lemma terminal_eq (h : Law g F p) (hx : Feasible g K B x)
    (hb : Block x a b) (bx : Band g x) (hab : a < b) :
    terminal g K B a b = x b := by
  have hl := lower_allowed hx.1 ((hb.2 a).mpr ⟨le_rfl,hb.1⟩)
  rw [terminal,div_eq_iff (denom_pos h hl hab).ne',← excess_eq hx hb]
  unfold denominator excess
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  split
  · rw [invert_tail h hx.1 hb bx n j ‹_› (by omega)]
    ring
  · ring

lemma reconstruction (h : Law g F p) (hx : Feasible g K B x)
    (hb : Block x a b) (bx : Band g x) : x = formula g K B a b := by
  let v : Row n := fun i => if a < i then
    backward g b 1 0 n i + terminal g K B a b * backward g b 0 1 n i else 0
  have hv (i : Fin n) (hi : a < i) :
      x i = backward g b 1 0 n i + terminal g K B a b * backward g b 0 1 n i := by
    by_cases ha : a < b
    · rw [terminal_eq h hx hb bx ha]
      exact invert_tail h hx.1 hb bx n i hi (by omega)
    have e : b < i := by omega
    rw [above_zero hx.1 hb e]
    cases n with
    | zero => exact Fin.elim0 i
    | succ d => simp [backward,e.ne',not_lt.mpr e.le]
  have he (i : Fin n) : x i = (if i = a then x a else 0) + v i := by
    unfold v
    rcases lt_trichotomy i a with hi|hi|hi
    · simp [below_zero hx.1 hb hi,hi.ne,not_lt.mpr hi.le]
    · simp [hi]
    · rw [ite_eq_right hi.ne',ite_eq_left hi,zero_add,hv i hi]
  have hm : K = x a + ∑ j, v j := by
    rw [← hx.1.1.2]
    rw [sum_congr rfl (fun i _ => he i),sum_add_distrib,Fintype.sum_ite_eq']
  funext i
  change x i = if i = a then K - ∑ j, v j else v i
  rw [he i]
  split
  · linarith only [hm, show v i=0 by unfold v; rw [ite_eq_right (by omega)]]
  · simp

lemma explicit_best (h : Law g F p) (hK : 0 < K) (hx : Best g F K B x) :
    ∃ a b, g.lo ≤ a ∧ Block x a b ∧
        (a < b → 0 < denominator g a b ∧ terminal g K B a b = x b) ∧
        x = formula g K B a b := by
  have bx := necessary h hx
  obtain ⟨a,b,ha,hb⟩ := no_holes h hK hx.1.1 bx
  exact ⟨a,b,ha,hb,fun e => ⟨denom_pos h ha e,terminal_eq h hx.1 hb bx e⟩,
    reconstruction h hx.1 hb bx⟩

/- IV. The sharp budget for straddling a prescribed site. -/

def atom (i : Fin n) (K : ℝ) : Row n := fun j => if j=i then K else 0

lemma atom_feasible (hK : 0 < K) (hi : g.lo ≤ i) :
    Feasible g K (g.T i*K) (atom i K) := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro j; unfold atom; split; exacts [hK.le,le_rfl]
  · simp [atom]
  · intro j hj
    simp [atom,show j ≠ i by omega]
  · simp [pair,atom,mul_ite]

lemma atom_only (h : Law g F p) (hx : Feasible g K (g.T i*K) x)
    (he : ¬Straddles x i) : x = atom i K := by
  let f : Row n := fun j => (g.T j-g.T i)*x j
  have hz : ∑ j, f j = 0 := by
    unfold f
    rw [contrast_identity g.T hx.1.1,hx.2,sub_self]
  have hall (j) : f j = 0 := by
    by_cases hl : ∃ u, u < i ∧ 0 < x u
    · obtain ⟨u,hu,hu'⟩ := hl
      have hn (w : Fin n) (_ : w ∈ (univ : Finset (Fin n))) : f w ≤ 0 := by
        rcases le_or_gt w i with hw|hw
        · exact mul_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr (h.inc.monotone hw)) (hx.1.1.1 w)
        have hw' : x w = 0 := le_antisymm
          (le_of_not_gt fun hp => he ⟨u,w,hu,hw,hu',hp⟩) (hx.1.1.1 w)
        simp [f,hw']
      exact (sum_eq_zero_iff_of_nonpos hn).mp hz j (mem_univ _)
    · have hp (w : Fin n) (_ : w ∈ (univ : Finset (Fin n))) : 0 ≤ f w := by
        rcases le_or_gt i w with hw|hw
        · exact mul_nonneg (sub_nonneg.mpr (h.inc.monotone hw)) (hx.1.1.1 w)
        have hw' : x w = 0 := le_antisymm
          (le_of_not_gt fun hp => hl ⟨w,hw,hp⟩) (hx.1.1.1 w)
        simp [f,hw']
      exact (sum_eq_zero_iff_of_nonneg hp).mp hz j (mem_univ _)
  have hs (j) (he : j ≠ i) : x j = 0 :=
    (mul_eq_zero.mp (hall j)).resolve_left (sub_ne_zero.mpr (h.inc.injective.ne he))
  funext j
  by_cases hj : j = i
  · rw [hj,atom,ite_eq_left rfl,← hx.1.1.2]
    exact (sum_eq_single_of_mem i (mem_univ _) fun k _ hk => hs k hk).symm
  · rw [atom,ite_eq_right hj,hs _ hj]

lemma straddle_large (h : Law g F p) (hi : Internal g i) (hx : Best g F K B x)
    (he : Straddles x i) : threshold g i < K := by
  have hz := ((necessary h hx) i hi).2 he
  have ht := tail_nn (x:=x) h hi (fun j _ => hx.1.1.1.1 j)
  obtain ⟨j,k,hj,hk,hp,_⟩ := he
  have hlt : x i < K := by
    have hsum : ∑ j, (if j = i then x i else (0:ℝ)) < ∑ j, x j := by
      apply sum_lt_sum
      · intro w _
        split
        · subst w; exact le_rfl
        · exact hx.1.1.1.1 w
      · exact ⟨j,mem_univ _,by rw [ite_eq_right hj.ne]; exact hp⟩
    simpa only [Fintype.sum_ite_eq',hx.1.1.1.2] using hsum
  unfold jump at hz
  rw [threshold,div_lt_iff₀ (h.pos i hi).2]
  linarith only [hz,ht,mul_lt_mul_of_pos_left hlt (h.pos i hi).2]

lemma straddle_exists (h : Law g F p) (hK : 0 < K) (hi : Internal g i)
    (he : threshold g i < K) :
    ∃ x, Best g F K (g.T i*K) x ∧ Straddles x i := by
  obtain ⟨x,hx⟩ := attain h ⟨_,atom_feasible hK hi.1.le⟩
  refine ⟨x,hx,?_⟩
  by_contra hs
  have hz := nonneg_jump h hx hi
  have ht : tail g (atom i K) i = 0 := by
    unfold tail atom
    apply sum_eq_zero
    intro j _
    split_ifs <;> first | omega | ring
  rw [atom_only h hx.1 hs,jump,ht,atom,ite_eq_left rfl] at hz
  rw [threshold,div_lt_iff₀ (h.pos i hi).2] at he
  linarith

theorem solution : BoundaryBandsTarget := by
  intro n g F p h K hK
  refine ⟨fun _ hf => unique h hf, fun _ x => criterion h x,
    fun _ _ hx => explicit_best h hK hx, ?_,?_⟩
  · intro B C x y hx hy he
    have hxy := ordered h hx hy he
    exact ⟨hxy,fun _ _ _ _ => ordered_blocks hx.1.1 hy.1.1 hxy⟩
  · intro i hi
    refine ⟨⟨?_,fun e => ⟨_,straddle_exists h hK hi e⟩⟩,straddle_exists h hK hi⟩
    rintro ⟨B,x,hx,he⟩
    exact straddle_large h hi hx he

end
end BoundaryBands
