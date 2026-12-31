module

public import TreeBroom.Target
import Mathlib.Tactic
import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

namespace TreeBroom
noncomputable section
open TreeRelease PoreCriterion SimpleGraph Finset

variable {n k x t : ℕ} {c : ℝ} {a : Fin n → ℕ}

/- Packing the marked transmission into the available ranks. -/

def cap (i : Fin n) := n-1-i.val

lemma cap_cast (i : Fin n) : (cap i : ℝ) = (n : ℝ)-1-i.val := by
  have he : cap i + 1 + i.val = n := by unfold cap; omega
  have hr : (cap i : ℝ) + 1 + i.val = (n : ℝ) := by exact_mod_cast he
  linarith

lemma total_cap (n : ℕ) : 2*(∑ i : Fin n, cap i) = n*(n-1) := by
  have he : (∑ i : Fin n, cap i) = ∑ i ∈ range n, i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => i) n]
    convert Equiv.sum_comp Fin.revPerm (fun i : Fin n => i.val) using 1
    refine sum_congr rfl fun i _ => ?_
    change n-1-i.val = n-(i.val+1)
    omega
  rw [he,mul_comm,sum_range_id_mul_two]

lemma packed_init (hn : 3 ≤ n) : depthSum n 1 0 = n-1 := by
  let j : Fin n := ⟨0,by omega⟩
  unfold depthSum
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp [packed,j]
  · intro u _ hu
    have h : ¬u.val < 1 := by
      intro hl
      exact hu (Fin.ext (show u.val = 0 by omega))
    simp [packed,h]

lemma packed_end (n : ℕ) : 2 * depthSum n (n-1) 0 = n*(n-1) := by
  rw [← total_cap]
  unfold depthSum
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold packed cap
  split_ifs <;> omega

lemma packed_split (hk : k < n) (x : ℕ) :
    depthSum n k x = depthSum n k 0 + x := by
  let j : Fin n := ⟨k,hk⟩
  have he (i : Fin n) : packed n k x i = packed n k 0 i + if j = i then x else 0 := by
    by_cases hi : j=i
    · subst i
      simp [packed,j]
    · have hn : i.val ≠ k := fun e => hi (Fin.ext e.symm)
      simp [packed,hi,hn]
  unfold depthSum
  simp_rw [he]
  rw [sum_add_distrib]
  simp

lemma packed_next (hk : k < n) :
    depthSum n (k+1) 0 = depthSum n k 0 + (n-1-k) := by
  rw [← packed_split hk]
  unfold depthSum
  refine sum_congr rfl fun i _ => ?_
  unfold packed
  split_ifs <;> omega

lemma in_range (hn : 3 ≤ n) (h : ℕ) (hl : n-1 ≤ h) (hu : 2*h ≤ n*(n-1)) :
    ∃ k x, Valid n k x ∧ depthSum n k x = h := by
  let s := (range n).filter fun j => 1 ≤ j ∧ depthSum n j 0 ≤ h
  have hs : 1 ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),le_rfl,(packed_init hn).le.trans hl⟩
  obtain ⟨k,hk,hm⟩ := exists_max_image s id ⟨1,hs⟩
  obtain ⟨hkn,hk1,hkh⟩ := mem_filter.mp hk
  have hk0 := mem_range.mp hkn
  have hx : h ≤ depthSum n k 0 + (n-1-k) := by
    by_cases he : k=n-1
    · subst k
      have := packed_end n
      omega
    rw [← packed_next hk0]
    by_contra! hg
    have h' : k+1 ≤ k := hm (k+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hg.le⟩)
    omega
  refine ⟨k,h - depthSum n k 0,⟨hk1,hk0,by omega⟩,?_⟩
  rw [packed_split hk0]
  omega

/- Sorted profiles. The only combinatorial constraint needed for the
inequalities is that each strict descendant occurs at a later rank. -/

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {r : V}
  {T : Weights V} {q : Rooted G r} {e : Fin n ≃ V}

omit [Nonempty V] in
lemma size_integer (q : Rooted G r) (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T) :
    ∀ v, ∃ b : ℕ, q.size T v = (b:ℝ)+1 := by
  apply q.from_tips (P := fun v => ∃ b : ℕ, q.size T v = (b:ℝ)+1)
  intro v ih
  choose! b hb using ih
  refine ⟨∑ w ∈ q.sons v, (b w + 1),?_⟩
  rw [q.split_size h ht v,add_comm]
  push_cast
  exact congrArg (· + 1) (sum_congr rfl hb)

omit [Nonempty V] in
lemma sorted_profile (h : G.IsTree) (hn : Fintype.card V = n) (r : V) :
    ∃ a : Fin n → ℕ, Profile G r a := by
  obtain ⟨T,ht⟩ := (response_exists (network h.connected) (fun _ => 1)).exists
  obtain ⟨q⟩ := rooted h.connected r
  choose b hb using size_integer q h ht
  let f := (Fintype.equivFinOfCardEq hn).symm
  let e := (Tuple.sortDesc (b ∘ f)).trans f
  have ha : Antitone (b ∘ e) := Tuple.antitone_sortDesc (b ∘ f)
  refine ⟨b ∘ e,ha,T,q,e,ht,?_,fun i => hb (e i)⟩
  intro i hi
  by_contra hr
  have hx := ha (show i ≤ e.symm r by omega)
  simp only [Function.comp_apply,Equiv.apply_symm_apply] at hx
  have hx' : (b r : ℝ) ≤ b (e i) := by exact_mod_cast hx
  linarith only [hb r,hb (e i),q.root_size (T := T),hx',q.upper_size h ht hr]

omit [Nonempty V] in
lemma later (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (ha : Antitone a) (hs : ∀ i, q.size T (e i) = (a i : ℝ)+1)
    {u v : V} (hv : v ∈ q.sons u) : e.symm u < e.symm v := by
  by_contra! hx
  have hx' : (a (e.symm u) : ℝ) ≤ a (e.symm v) := by exact_mod_cast ha hx
  have hu := hs (e.symm u)
  have hw := hs (e.symm v)
  simp only [Equiv.apply_symm_apply] at hu hw
  linarith only [hu,hw,hx',q.size_child h ht hv]

omit [Nonempty V] [DecidableRel G.Adj] in
lemma sum_sons_in (q : Rooted G r) (T : Weights V) (s : Finset V) :
    (∑ u ∈ s, ∑ v ∈ q.sons u, q.size T v) =
      ∑ v ∈ (branches r).filter (fun v => q.up v ∈ s), q.size T v := by
  simp only [Rooted.sons,sum_filter]
  rw [sum_comm]
  simp

omit [Nonempty V] in
lemma rank_cap (h : G.IsTree) (hp : Profile G r a) (i : Fin n) : a i ≤ cap i := by
  obtain ⟨ha,T,q,e,ht,_,hs⟩ := hp
  let s := (Ici i).image e
  let v := e i
  have hv : v ∈ s := mem_image.mpr ⟨i,mem_Ici.mpr le_rfl,rfl⟩
  have he : s.card = n-i.val := by unfold s; rw [card_image_of_injective _ e.injective,Fin.card_Ici]
  have hsub : (branches r).filter (fun w => q.up w ∈ s) ⊆ s.erase v := by
    intro w hw
    obtain ⟨hwr,hw'⟩ := mem_filter.mp hw
    obtain ⟨j,hj,hj'⟩ := mem_image.mp hw'
    have hx := later h ht ha hs (q.member_up (mem_branches.mp hwr))
    rw [← hj',Equiv.symm_apply_apply] at hx
    have hi := lt_of_le_of_lt (mem_Ici.mp hj) hx
    refine mem_erase.mpr ⟨?_,mem_image.mpr ⟨e.symm w,mem_Ici.mpr hi.le,e.apply_symm_apply _⟩⟩
    intro h'
    rw [h',show v=e i from rfl,Equiv.symm_apply_apply] at hi
    exact lt_irrefl _ hi
  have hl := sum_le_sum_of_subset_of_nonneg (f := q.size T) hsub
    (fun w _ _ => zero_le_one.trans (q.one_size h ht w))
  rw [← sum_sons_in] at hl
  have hsum : (∑ u ∈ s, q.size T u) =
      (s.card : ℝ) + ∑ u ∈ s, ∑ w ∈ q.sons u, q.size T w := by
    have hz := sum_congr (show s=s from rfl) (fun u _ => q.split_size h ht u)
    simpa [sum_add_distrib] using hz
  have hs' : q.size T v = (a i : ℝ)+1 := hs i
  have bound : (a i : ℝ)+1 ≤ (s.card : ℝ) := by
    linarith only [hs',hl,hsum,sum_erase_add s (q.size T) hv]
  have hb : a i + 1 ≤ s.card := by exact_mod_cast bound
  unfold cap
  omega

/- The two distance sums become a first and a second moment of the profile. -/

lemma counts (h : G.IsTree) (hn : Fintype.card V = n)
    (ht : Response (rates G) (fun _ => 1) T)
    (hs : ∀ i, q.size T (e i) = (a i : ℝ)+1) :
    transmission G r = (∑ i, a i : ℕ) ∧
    wiener G = (n:ℝ)*(n-1)+(n-2)*transmission G r - ∑ i, (a i : ℝ)^2 := by
  have hx : (∑ i, q.size T (e i)) = transmission G r + (n:ℝ) := by
    rw [e.sum_comp,← sum_erase_add univ (q.size T) (mem_univ r),
      q.root_size,show univ.erase r = branches r from rfl,q.total_size h ht,hn]
  have hy : (∑ i, q.size T (e i)*((n:ℝ) - q.size T (e i))) = wiener G := by
    rw [e.sum_comp (fun v => q.size T v*((n:ℝ) - q.size T v)),
      ← sum_erase_add univ _ (mem_univ r),q.root_size,← hn,sub_self,mul_zero,add_zero]
    exact q.total_cross h ht
  simp only [hs,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at hx
  have hz : (∑ i, (a i : ℝ)) = transmission G r := add_right_cancel hx
  refine ⟨by simpa using hz.symm,?_⟩
  have he (i : Fin n) : q.size T (e i)*((n:ℝ)-q.size T (e i)) =
      ((n:ℝ)-1)+((n:ℝ)-2)*a i-(a i : ℝ)^2 := by rw [hs]; ring
  simp_rw [he] at hy
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,hz,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hy
  exact hy.symm

lemma profile_counts (h : G.IsTree) (hn : Fintype.card V = n) (hp : Profile G r a) :
    transmission G r = (∑ i, a i : ℕ) ∧
    wiener G = (n:ℝ)*(n-1)+(n-2)*transmission G r - ∑ i, (a i : ℝ)^2 := by
  obtain ⟨_,_,_,_,ht,_,hs⟩ := hp
  exact counts h hn ht hs

lemma depth_bounds (h : G.IsTree) (hn : Fintype.card V = n)
    (hl : 3 ≤ n) (hp : Profile G r a) :
    (n:ℝ)-1 ≤ transmission G r ∧ 2*transmission G r ≤ (n:ℝ)*(n-1) := by
  let i : Fin n := ⟨0,by omega⟩
  have hx := (profile_counts h hn hp).1
  have hy : (∑ j, a j) ≤ ∑ j, cap j := sum_le_sum fun j _ => rank_cap h hp j
  obtain ⟨_,T,q,e,_,hr,hs⟩ := hp
  have he := hs i
  rw [hr i rfl,q.root_size,hn] at he
  constructor
  · have h0 : (a i : ℝ) ≤ (∑ j, a j : ℕ) := by
      exact_mod_cast single_le_sum (f := a) (fun j _ => Nat.zero_le _) (mem_univ i)
    linarith only [h0,hx,he]
  · have h2 : 2*(∑ j, a j) ≤ n*(n-1) := by rw [← total_cap]; omega
    rw [hx]
    have hm : 2*((∑ j, a j : ℕ):ℝ) ≤ (n:ℝ)*(↑(n-1 : ℕ):ℝ) := by exact_mod_cast h2
    rwa [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hm

/- A quantitative packing inequality. Monotonicity is only used relative
to the split rank k, so the argument also covers ties at the split. -/

lemma stability (h : G.IsTree) (hn : Fintype.card V = n)
    (hp : Profile G r a) (hv : Valid n k x) (hh : transmission G r = depthSum n k x) :
    (∑ i, ((a i : ℝ) - packed n k x i)^2) ≤ wiener G - indexValue n k x := by
  let j : Fin n := ⟨k,hv.2.1⟩
  let b := packed n k x
  have cross (i : Fin n) : 0 ≤ ((b i : ℝ)-a i)*((a i : ℝ)-a j) := by
    rcases lt_trichotomy i j with h1|h1|h1
    · have hb : b i = cap i := ite_eq_left (show i.val < k from h1)
      rw [hb]
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast rank_cap h hp i))
        (sub_nonneg.mpr (by exact_mod_cast hp.1 h1.le))
    · simp [h1]
    · have h2 : k < i.val := h1
      have hb : b i = 0 := by simp [b,packed,h2.not_gt,h2.ne']
      rw [hb,Nat.cast_zero]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Nat.cast_nonneg _))
        (sub_nonpos.mpr (by exact_mod_cast hp.1 h1.le))
  obtain ⟨hs,hw⟩ := profile_counts h hn hp
  have hz : (∑ i, ((b i : ℝ)-a i)) = 0 := by
    rw [sum_sub_distrib,sub_eq_zero]
    simpa [depthSum,b] using hh.symm.trans hs
  have hm (i : Fin n) : ((a i : ℝ)-b i)^2 ≤
      (b i : ℝ)^2 - (a i : ℝ)^2 - 2*a j*((b i : ℝ)-a i) := by
    linarith only [cross i]
  have hu := sum_le_sum (s := univ) fun i _ => hm i
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,hz,mul_zero,sub_zero] at hu
  rw [hw,hh,indexValue]
  change _ ≤ _ - (_ - ∑ i, (b i : ℝ)^2)
  linarith only [hu]

lemma equality_profile (h : G.IsTree) (hn : Fintype.card V = n)
    (hp : Profile G r a) (hv : Valid n k x) (hh : transmission G r = depthSum n k x)
    (hw : wiener G = indexValue n k x) : a = packed n k x := by
  have hl := stability h hn hp hv hh
  rw [hw,sub_self] at hl
  funext i
  have h1 := single_le_sum (s := univ)
    (f := fun j => ((a j : ℝ)-packed n k x j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hz := le_antisymm (h1.trans hl) (sq_nonneg _)
  exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

/- The saturated ranks form a stem. Every later parent lies past each
completed stem edge, since a size decrease of one forces a unique child. -/

omit [Fintype V] [Nonempty V] [DecidableEq V] [DecidableRel G.Adj] in
lemma not_marked (hr : ∀ i : Fin n, i.val = 0 → e i = r)
    {i : Fin n} (hi : 0 < i.val) : e i ≠ r := by
  let j : Fin n := ⟨0,by omega⟩
  intro he
  have hx := e.injective (he.trans (hr j rfl).symm)
  have : j.val = 0 := rfl
  omega

omit [Nonempty V] in
lemma size_by_card (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    {v : V} (htip : ∀ w ∈ q.sons v, q.size T w = 1) :
    q.size T v = ((q.sons v).card : ℝ)+1 := by
  rw [q.split_size h ht v,add_comm]
  have he : (∑ u ∈ q.sons v, q.size T u) = ∑ _u ∈ q.sons v, (1:ℝ) :=
    sum_congr rfl htip
  simp [he]

omit [Nonempty V] in
lemma stem_lower (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hr : ∀ i : Fin n, i.val = 0 → e i = r)
    (hf : ∀ i : Fin n, i.val < k → q.size T (e i) = (n:ℝ)-i.val)
    (hl : ∀ j : Fin n, 0 < j.val → (e.symm (q.up (e j))).val < j.val) :
    ∀ d : ℕ, d < k → ∀ j : Fin n, d < j.val → d ≤ (e.symm (q.up (e j))).val := by
  intro d
  induction d with
  | zero => exact fun _ _ _ => Nat.zero_le _
  | succ d ih =>
    intro hd j hj
    let i : Fin n := ⟨d+1,by omega⟩
    have hi : i.val = d+1 := rfl
    let p := e.symm (q.up (e i))
    have hp : p.val = d := by
      have h1 := ih (by omega) i (by omega)
      have h2 := hl i (by omega)
      unfold p
      omega
    have he : q.up (e i) = e p := (e.apply_symm_apply _).symm
    have hm : e i ∈ q.sons (e p) := q.mem_sons.mpr ⟨not_marked hr (by omega),he⟩
    have h1 : (q.sons (e p)).card ≤ 1 := by
      apply (q.only_son h ht hm).mp
      rw [hf i (by omega),hf p (by omega),hp,hi,Nat.cast_add,Nat.cast_one]
      ring
    have hj' := ih (by omega) j (by omega)
    by_contra! hn
    have hpj : e.symm (q.up (e j)) = p := Fin.ext (by omega)
    have hmj : e j ∈ q.sons (e p) :=
      q.mem_sons.mpr ⟨not_marked hr (by omega),by rw [← hpj,Equiv.apply_symm_apply]⟩
    have := e.injective (card_le_one.mp h1 _ hm _ hmj)
    omega

omit [Nonempty V] in
lemma fan_of_profile (h : G.IsTree) (hv : Valid n k x)
    (hp : Profile G r (packed n k x)) : Fan G r n k x := by
  obtain ⟨ha,T,q,e,ht,hr,hs⟩ := hp
  have hl (i : Fin n) (hi : 0 < i.val) : (e.symm (q.up (e i))).val < i.val := by
    have hx := later h ht ha hs (q.member_up (not_marked hr hi))
    rw [e.symm_apply_apply] at hx
    exact hx
  have hf (i : Fin n) (hi : i.val < k) : q.size T (e i) = (n:ℝ)-i.val := by
    rw [hs,show packed n k x i = cap i from ite_eq_left hi,cap_cast]
    ring
  have htips (i : Fin n) (hi : k < i.val) : q.size T (e i) = 1 := by
    simp [hs,packed,hi.not_gt,hi.ne']
  have hd := stem_lower h ht hr hf hl
  refine ⟨q,e,hr,?_,?_,?_⟩
  · intro i j hj hij
    have hh := hd i.val (by omega) j (by omega)
    have hx := hl j (by omega)
    exact e.symm.injective (by rw [Equiv.symm_apply_apply]; exact Fin.ext (by omega))
  · intro i hi
    have h1 := hd (k-1) (by have := hv.1; omega) i (by omega)
    have h2 : (e.symm (q.up (e i))).val ≤ k := by
      by_contra! hn
      have he := htips _ hn
      rw [Equiv.apply_symm_apply] at he
      linarith only [he,q.one_size h ht (e i),
        q.size_child h ht (q.member_up (not_marked hr (show 0 < i.val by omega)))]
    omega
  · intro i hi
    have hh (w) (hw : w ∈ q.sons (e i)) : q.size T w = 1 := by
      have hlw := later h ht ha hs hw
      rw [Equiv.symm_apply_apply] at hlw
      simpa using htips (e.symm w) (by omega)
    have he := size_by_card h ht hh
    rw [hs] at he
    simpa [packed,hi] using he.symm

/- Reading the edge counts in the opposite direction verifies every
realization, including the split with zero leaves on its second hub. -/

lemma counts_of_fan (h : G.IsTree) (hn : Fintype.card V = n)
    (hf : Fan G r n k x) :
    transmission G r = depthSum n k x ∧ wiener G = indexValue n k x := by
  obtain ⟨q,e,hr,hs,hb,hx⟩ := hf
  obtain ⟨T,ht⟩ := (response_exists (network h.connected) (fun _ => 1)).exists
  have place {i : Fin n} {v : V} (hw : v ∈ q.sons (e i)) :
      (i.val+1 = (e.symm v).val ∧ (e.symm v).val ≤ k) ∨
      (k < (e.symm v).val ∧ (i.val=k-1 ∨ i.val=k)) := by
    obtain ⟨hne,hup⟩ := q.mem_sons.mp hw
    let j := e.symm v
    have hj : 0 < j.val := by
      by_contra! hj
      have hh := hr j (by omega)
      exact hne ((e.apply_symm_apply v).symm.trans hh)
    rcases le_or_gt j.val k with hk|hk
    · let p : Fin n := ⟨j.val-1,by omega⟩
      have hp : p.val + 1 = j.val := by dsimp [p]; omega
      have hp' := hs p j hk hp
      rw [show e j=v from e.apply_symm_apply v,hup] at hp'
      rw [e.injective hp']
      exact Or.inl ⟨hp,hk⟩
    · have hp := hb j hk
      rw [show e j=v from e.apply_symm_apply v,hup,Equiv.symm_apply_apply] at hp
      exact Or.inr ⟨hk,hp⟩
  have tip (i : Fin n) (hi : k < i.val) : q.size T (e i) = 1 := by
    have he : q.sons (e i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hu
      have := place hu
      omega
    rw [q.split_size h ht,he,sum_empty,add_zero]
  have filled (d : ℕ) : ∀ i : Fin n, i.val = d → i.val < k →
      q.size T (e i) = (n:ℝ)-i.val := by
    induction d with
    | zero =>
      intro i hi _
      rw [hr i hi,q.root_size,hn,hi,Nat.cast_zero,sub_zero]
    | succ d ih =>
      intro i hi hk
      let j : Fin n := ⟨d,by omega⟩
      have hj : j.val = d := rfl
      have he : e i ∈ q.sons (e j) :=
        q.mem_sons.mpr ⟨not_marked hr (by omega),hs j i hk.le (by omega)⟩
      have hh (v) (hu : v ∈ q.sons (e j)) : v = e i := by
        have := place hu
        have hy : e.symm v = i := Fin.ext (by omega)
        exact e.symm.injective (by rw [Equiv.symm_apply_apply,hy])
      have hm : (q.sons (e j)).card ≤ 1 :=
        card_le_one.mpr fun u hu v hv => (hh u hu).trans (hh v hv).symm
      rw [(q.only_son h ht he).mpr hm,ih j hj (by omega),hi,hj,Nat.cast_add,Nat.cast_one]
      ring
  have hp (i : Fin n) : q.size T (e i) = (packed n k x i : ℝ)+1 := by
    rcases lt_trichotomy i.val k with hi|hi|hi
    · rw [filled i.val i rfl hi,show packed n k x i = cap i from ite_eq_left hi,cap_cast]
      ring
    · have hh (v) (hu : v ∈ q.sons (e i)) : q.size T v = 1 := by
        have := place hu
        simpa using tip (e.symm v) (by omega)
      simp [size_by_card h ht hh,hx i hi,packed,hi]
    · simp [tip i hi,packed,hi.not_gt,hi.ne']
  obtain ⟨ha,hw⟩ := counts h hn ht hp
  refine ⟨ha,?_⟩
  rw [hw,ha]
  rfl

lemma fan_iff (h : G.IsTree) (hn : Fintype.card V = n)
    (hp : Profile G r a) (hv : Valid n k x) :
    Fan G r n k x ↔ transmission G r = depthSum n k x ∧ wiener G = indexValue n k x := by
  refine ⟨counts_of_fan h hn,fun ⟨hh,hw⟩ => ?_⟩
  have he := equality_profile h hn hp hv hh hw
  subst a
  exact fan_of_profile h hv hp

/- A concrete tree on Fin n. Its backward map strictly decreases every
positive label. Counting its edges gives acyclicity. -/

def back (k x : ℕ) (i : Fin n) : Fin n :=
  ⟨if i.val ≤ k then i.val-1 else if i.val ≤ k+x then k else k-1,by
    split_ifs <;> omega⟩

def model (n k x : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j => back k x i = j)

lemma back_less {i : Fin n} (hi : 0 < i.val) : back k x i < i := by
  change (back k x i).val < i.val
  unfold back
  simp only
  split_ifs <;> omega

lemma back_zero {i : Fin n} (hi : i.val = 0) : back k x i = i := by
  apply Fin.ext
  simp [back,hi]

lemma model_edge {i : Fin n} (hi : 0 < i.val) :
    (model n k x).Adj i (back k x i) :=
  ⟨(back_less hi).ne',Or.inl rfl⟩

lemma model_connected {z : Fin n} (hz : z.val = 0) : (model n k x).Connected := by
  classical
  let _ : Nonempty (Fin n) := ⟨z⟩
  have hr (v : Fin n) : (model n k x).Reachable v z := by
    by_contra hv
    obtain ⟨u,hu,hm⟩ := exists_min_image
      (univ.filter fun i => ¬(model n k x).Reachable i z) id ⟨v,by simp [hv]⟩
    have hh := (mem_filter.mp hu).2
    have hpos : 0 < u.val := by
      by_contra! hc
      have : u = z := Fin.ext (by omega)
      exact hh (this ▸ Reachable.rfl)
    have he : ¬(model n k x).Reachable (back k x u) z :=
      fun ht => hh ((model_edge hpos).reachable.trans ht)
    exact (back_less hpos).not_ge (hm _ (mem_filter.mpr ⟨mem_univ _,he⟩))
  exact ⟨fun i j => (hr i).trans (hr j).symm⟩

lemma model_tree {z : Fin n} (hz : z.val = 0) : (model n k x).IsTree := by
  classical
  have hc : (model n k x).Connected := model_connected hz
  refine isTree_iff_connected_and_card.mpr ⟨hc,le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  let f := fun i : Fin n => s(i,back k x i)
  have hsub : (model n k x).edgeFinset ⊆ (branches z).image f := by
    intro a
    induction a using Sym2.inductionOn with
    | hf i j =>
      intro he
      obtain ⟨hne,he⟩ := ((model n k x).mem_edgeSet).mp (mem_edgeFinset.mp he)
      rcases he with ha|ha
      · have hi : i ≠ z := by
          intro e
          subst i
          exact hne ((back_zero hz).symm.trans ha)
        exact mem_image.mpr ⟨i,mem_branches.mpr hi,by simp [f,ha]⟩
      · have hj : j ≠ z := by
          intro e
          subst j
          exact hne (ha.symm.trans (back_zero hz))
        exact mem_image.mpr ⟨j,mem_branches.mpr hj,by rw [show f j = s(j,i) by simp [f,ha],Sym2.eq_swap]⟩
  have hl := (card_le_card hsub).trans card_image_le
  rw [Nat.card_eq_fintype_card,← edgeFinset_card,Nat.card_eq_fintype_card]
  exact (Nat.add_le_add_right hl 1).trans (branch_count z).le

lemma model_up {z : Fin n} (hz : z.val = 0) (q : Rooted (model n k x) z) :
    ∀ i, q.up i = back k x i := by
  apply q.from_root (P := fun i => q.up i = back k x i)
  · rw [q.fixed,back_zero hz]
  intro i hi ih
  obtain ⟨_,hij⟩ := q.edge i hi
  rcases hij with he|he
  · exact he.symm
  have hcy : q.up (q.up i) = i := ih.trans he
  have hj : q.up i ≠ z := by
    intro e
    rw [e,q.fixed] at hcy
    exact hi hcy.symm
  have h1 := q.step _ hj
  rw [hcy] at h1
  have h2 := q.step i hi
  omega

lemma model_fan {z : Fin n} (hz : z.val = 0) (hv : Valid n k x) :
    Fan (model n k x) z n k x := by
  obtain ⟨hk,hkn,hx⟩ := hv
  have h : (model n k x).IsTree := model_tree hz
  obtain ⟨q⟩ := rooted h.connected z
  have hu := model_up hz q
  refine ⟨q,Equiv.refl _,fun i hi => Fin.ext (hi.trans hz.symm),?_,?_,?_⟩
  · intro i j hj hij
    change q.up j = i
    rw [hu]
    apply Fin.ext
    simp only [back,ite_eq_left hj]
    omega
  · intro i hi
    change (q.up i).val = k-1 ∨ (q.up i).val = k
    simp only [hu,back,ite_eq_right hi.not_ge]
    split <;> simp
  · intro i hi
    let j : Fin n := ⟨k+x,by omega⟩
    have hj : j.val = k+x := rfl
    have hs : q.sons i = Ioc i j := by
      ext v
      rw [q.mem_sons,mem_Ioc,hu,Fin.ext_iff]
      simp only [back]
      split_ifs <;> omega
    change (q.sons i).card = x
    rw [hs,Fin.card_Ioc,hj,hi]
    omega

lemma model_mark {z : Fin n} (hz : z.val = 0) (hkn : k < n) (hk : 2 ≤ k) :
    ∃! b, (model n k x).Adj z b := by
  have h2 : 1 < n := by omega
  let b : Fin n := ⟨1,h2⟩
  have hb : b.val = 1 := rfl
  refine ⟨b,⟨by omega,Or.inr ?_⟩,?_⟩
  · apply Fin.ext
    simp only [back,hb,hz]
    split_ifs <;> omega
  · intro u hu
    obtain ⟨hn,he⟩ := hu
    rcases he with he|he
    · exact (hn ((back_zero hz).symm.trans he)).elim
    · rw [Fin.ext_iff] at he
      simp only [back] at he
      split_ifs at he <;> omega

lemma realizations (hl : 3 ≤ n) : Realization n := by
  classical
  refine ⟨in_range hl,?_⟩
  intro k x hv
  let z : Fin n := ⟨0,by omega⟩
  have hz : z.val = 0 := rfl
  have h : (model n k x).IsTree := model_tree hz
  have hf := model_fan hz hv
  let _ : Nonempty (Fin n) := ⟨z⟩
  obtain ⟨hh,hw⟩ := counts_of_fan h (Fintype.card_fin n) hf
  exact ⟨model n k x,z,h,hf,hh,hw,model_mark hz hv.2.1⟩

/- Supporting lines. The rankwise penalty is the sum of a linear term
and a nonnegative concave quadratic vanishing at both endpoints. -/

def slope (n : ℕ) (c : ℝ) (j : ℕ) : ℝ := c*((j:ℝ)-1)-n

def penalty (n : ℕ) (c : ℝ) (b : ℕ) : ℝ :=
  ((c*(n-2)-n)*b) - c*(b:ℝ)^2

def base (c : ℝ) (i : Fin n) : ℝ := min 0 ((cap i : ℝ) * slope n c i.val)

def Correct (c : ℝ) (i : Fin n) (b : ℕ) : Prop :=
  (b = 0 ∧ 0 ≤ slope n c i.val) ∨ (b = cap i ∧ slope n c i.val ≤ 0)

lemma one_term (hc : 0 ≤ c) {i : Fin n} {b : ℕ} (hb : b ≤ cap i) :
    base c i ≤ penalty n c b ∧
    (penalty n c b = base c i ↔ Correct c i b) := by
  let d := slope n c i.val
  have hl : (b:ℝ) ≤ cap i := by exact_mod_cast hb
  have hb0 : 0 ≤ (b:ℝ) := Nat.cast_nonneg _
  have ht : 0 ≤ c*b*((cap i:ℝ)-b) :=
    mul_nonneg (mul_nonneg hc hb0) (sub_nonneg.mpr hl)
  have he : penalty n c b = (b:ℝ)*d + c*b*((cap i:ℝ)-b) := by
    unfold d slope penalty
    rw [cap_cast]
    ring
  change min 0 ((cap i:ℝ)*d) ≤ _ ∧ (_ = min 0 ((cap i:ℝ)*d) ↔ _)
  rw [he]
  rcases lt_trichotomy d 0 with hd|hd|hd
  · rw [min_eq_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hd.le)]
    have ht' := mul_le_mul_of_nonpos_right hl hd.le
    refine ⟨ht'.trans (le_add_of_nonneg_right ht),fun hh => Or.inr ⟨?_,hd.le⟩,?_⟩
    · by_contra hn
      have hx : (b:ℝ) < cap i := by exact_mod_cast lt_of_le_of_ne hb hn
      linarith only [hh,ht,mul_lt_mul_of_neg_right hx hd]
    · rintro (⟨_,hx⟩|⟨rfl,_⟩)
      · exact (hd.not_ge hx).elim
      simp
  · have hpos : 0 < c := by
      by_contra! hz
      have hx : 0 < (n:ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
      unfold d slope at hd
      rw [le_antisymm hz hc] at hd
      linarith
    rw [hd]
    simp only [mul_zero,min_self,zero_add]
    refine ⟨ht,?_,?_⟩
    · intro hz
      rcases mul_eq_zero.mp hz with he|he
      · exact Or.inl ⟨by exact_mod_cast (mul_eq_zero.mp he).resolve_left hpos.ne',hd.ge⟩
      · exact Or.inr ⟨by exact_mod_cast (sub_eq_zero.mp he).symm,hd.le⟩
    · rintro (⟨rfl,_⟩|⟨rfl,_⟩) <;> simp
  · rw [min_eq_left (mul_nonneg (Nat.cast_nonneg _) hd.le)]
    refine ⟨add_nonneg (mul_nonneg hb0 hd.le) ht,fun hh => Or.inl ⟨?_,hd.le⟩,?_⟩
    · by_contra hn
      have hx : 0 < (b:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      linarith only [hh,ht,mul_pos hx hd]
    · rintro (⟨rfl,_⟩|⟨_,hx⟩)
      · simp
      exact (hd.not_ge hx).elim

lemma weighted_sum (a : Fin n → ℕ) (c : ℝ) :
    c * ((n:ℝ)*(n-1) + (n-2)*(∑ i, a i : ℕ) - ∑ i, (a i : ℝ)^2) -
      n * ((∑ i, a i : ℕ):ℝ) = c*n*(n-1) + ∑ i, penalty n c (a i) := by
  simp only [Nat.cast_sum,penalty,sum_sub_distrib,← mul_sum]
  ring

lemma profile_price (h : G.IsTree) (hn : Fintype.card V = n)
    (hp : Profile G r a) (hc : 0 ≤ c) :
    front n c ≤ c * wiener G - n * transmission G r ∧
    (c * wiener G - n * transmission G r = front n c ↔
      ∀ i, Correct c i (a i)) := by
  obtain ⟨hx,hw⟩ := profile_counts h hn hp
  rw [hw,hx,weighted_sum]
  change c*n*(n-1) + (∑ i, base c i) ≤ _ ∧
    (_ = c*n*(n-1) + (∑ i, base c i) ↔ _)
  rw [add_le_add_iff_left,add_right_inj]
  have hi (i : Fin n) := one_term hc (rank_cap h hp i)
  refine ⟨sum_le_sum fun i _ => (hi i).1,?_⟩
  rw [← sub_eq_zero,← sum_sub_distrib,
    sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hi i).1)]
  simp only [mem_univ,forall_true_left,sub_eq_zero,fun i => (hi i).2]

/- The active upper endpoints form an initial segment. The only possible
tie is a single rank at which the slope is zero. -/

lemma handle_valid (ht : Handle n c t) : Valid n (t+1) 0 := by
  obtain ⟨ht1,ht2,_⟩ := ht
  exact ⟨by omega,by omega,Nat.zero_le _⟩

lemma correct_packed (hc : 0 ≤ c) (ht : Handle n c t) (i : Fin n) :
    Correct c i (packed n (t+1) 0 i) := by
  obtain ⟨ht1,ht2,hl,hu⟩ := ht
  by_cases hi : i.val < t+1
  · refine Or.inr ⟨ite_eq_left hi,?_⟩
    have hj : (i.val:ℝ) ≤ t := by exact_mod_cast (show i.val ≤ t by omega)
    apply sub_nonpos.mpr
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hj 1) hc).trans hl
  have hb : packed n (t+1) 0 i = 0 := by simp [packed,hi]
  by_cases hk : cap i = 0
  · rcases le_total 0 (slope n c i.val) with he|he
    · exact Or.inl ⟨hb,he⟩
    exact Or.inr ⟨hb.trans hk.symm,he⟩
  unfold cap at hk
  have hx := hu.resolve_left (by omega)
  have hj : (t:ℝ) + 1 ≤ i.val := by exact_mod_cast (show t+1 ≤ i.val by omega)
  exact Or.inl ⟨hb,sub_nonneg.mpr (hx.trans (mul_le_mul_of_nonneg_left
    (le_sub_iff_add_le.mpr hj) hc))⟩

lemma get_handle (hl : 3 ≤ n) (ha : Antitone a) (hh : ∀ i, Correct c i (a i)) :
    ∃ t, Handle n c t ∧ a = packed n (t+1) 0 := by
  let j : Fin n := ⟨1,by omega⟩
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hj : slope n c j.val < 0 := by simp [slope,j,hn]
  have hj' : 0 < a j := by
    have hp := (hh j).resolve_left fun h => hj.not_ge h.2
    rw [hp.1]
    simp only [cap,j]
    omega
  let s := univ.filter (fun i => 0 < a i)
  obtain ⟨p,hp,hm⟩ := exists_max_image s Fin.val ⟨j,mem_filter.mpr ⟨mem_univ _,hj'⟩⟩
  have hpos := (mem_filter.mp hp).2
  have ht1 : 1 ≤ p.val := hm j (mem_filter.mpr ⟨mem_univ _,hj'⟩)
  have he := (hh p).resolve_left fun h => hpos.ne' h.1
  have ht2 : p.val ≤ n-2 := by
    rw [he.1] at hpos
    unfold cap at hpos
    omega
  have zero (i : Fin n) (hi : p.val < i.val) : a i = 0 := by
    by_contra hn
    exact hi.not_ge (hm i (mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero hn⟩))
  refine ⟨p.val,⟨ht1,ht2,sub_nonpos.mp he.2,?_⟩,?_⟩
  · by_cases hlast : p.val = n-2
    · exact Or.inl hlast
    let i : Fin n := ⟨p.val+1,by omega⟩
    have hz := zero i (by dsimp [i]; omega)
    have hs : a i ≠ cap i := by rw [hz]; unfold cap; dsimp [i]; omega
    have hl' := ((hh i).resolve_right (fun h => hs h.1)).2
    right
    simpa [slope,i] using hl'
  · funext i
    by_cases hi : i.val < p.val+1
    · have hx := hpos.trans_le (ha (show i ≤ p by omega))
      exact ((hh i).resolve_left fun h => hx.ne' h.1).1.trans (ite_eq_left hi).symm
    simp [zero i (by omega),packed,hi]

lemma handle_exists (hl : 3 ≤ n) (c : ℝ) (_hc : 0 ≤ c) : ∃ t, Handle n c t := by
  classical
  let s := (range (n-1)).filter fun j : ℕ => 1 ≤ j ∧ c*((j:ℝ)-1) ≤ n
  have hs : 1 ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),le_rfl,by simp⟩
  obtain ⟨p,hp,hm⟩ := exists_max_image s id ⟨1,hs⟩
  obtain ⟨hp',h1,h2⟩ := mem_filter.mp hp
  have hn := mem_range.mp hp'
  refine ⟨p,h1,by omega,h2,?_⟩
  by_cases he : p = n-2
  · exact Or.inl he
  right
  by_contra! hlt
  have hh : p+1 ∈ s :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by simpa using hlt.le⟩
  exact (Nat.lt_succ_self p).not_ge (hm _ hh)

lemma support (h : G.IsTree) (hn : Fintype.card V = n)
    (hl : 3 ≤ n) (hp : Profile G r a) (c : ℝ) (hc : 0 ≤ c) :
    front n c ≤ c * wiener G - n * transmission G r ∧
    (c * wiener G - n * transmission G r = front n c ↔
      ∃ t, Handle n c t ∧ Fan G r n (t+1) 0) := by
  obtain ⟨hlo,he⟩ := profile_price h hn hp hc
  rw [he]
  refine ⟨hlo,?_,?_⟩
  · intro hh
    obtain ⟨t,ht,ha⟩ := get_handle hl hp.1 hh
    subst a
    exact ⟨t,ht,fan_of_profile h (handle_valid ht) hp⟩
  · rintro ⟨t,ht,hf⟩
    obtain ⟨hh,hw⟩ := counts_of_fan h hn hf
    rw [equality_profile h hn hp (handle_valid ht) hh hw]
    exact correct_packed hc ht

lemma leaf_extrema (h : G.IsTree) (hn : Fintype.card V = n)
    (hl : 3 ≤ n) (hp : Profile G r a) (ht : Response (rates G) (fun _ => 1) T)
    {b : V} (hb : LeafEdge G r b) :
    leastGap n ≤ score T r - score T b ∧
    (score T r - score T b = leastGap n ↔
      ∃ t, Handle n 4 t ∧ Fan G r n (t+1) 0) := by
  rw [leaf_formula h ht hb,hn,leastGap,sub_le_sub_iff_right,sub_left_inj]
  exact support h hn hl hp 4 (by norm_num)

/- The exact quasi-polynomial and the sign change. -/

lemma fourth (hl : 3 ≤ n) : Handle n 4 ((n+3)/4) := by
  refine ⟨by omega,by omega,?_,Or.inr ?_⟩
  · have he : 4*(((n+3)/4 : ℕ):ℝ) ≤ (n:ℝ)+3 := by
      exact_mod_cast (show 4*((n+3)/4) ≤ n+3 by omega)
    linarith
  · exact_mod_cast (show n ≤ 4*((n+3)/4) by omega)

def marginal (n j : ℕ) : ℝ :=
  ((n:ℝ)-1-j)*(4*((j:ℝ)-1)-n)

def truncated (n t : ℕ) (i : Fin n) : ℝ :=
  if i.val < t+1 then marginal n i.val else 0

lemma marginal_sum (n t : ℕ) :
    6 * (4*(n:ℝ)*(n-1)+(∑ j ∈ range (t+1), marginal n j)-n*(n-1)) = sixGap n t := by
  induction t with
  | zero =>
    rw [sum_range_succ,sum_range_zero,zero_add]
    simp only [marginal,sixGap,Nat.cast_zero]
    ring
  | succ t ih =>
    rw [sum_range_succ]
    unfold sixGap at ih ⊢
    rw [marginal,Nat.cast_add,Nat.cast_one]
    linarith only [ih]

lemma truncation (ht : t < n) :
    6 * (4*(n:ℝ)*(n-1)+(∑ i, truncated n t i)-n*(n-1)) = sixGap n t := by
  have he : (range n).filter (fun j => j<t+1) = range (t+1) := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  unfold truncated
  rw [Fin.sum_univ_eq_sum_range (fun i => if i<t+1 then marginal n i else 0) n,
     ← sum_filter,he,marginal_sum]

lemma gap_formula (n : ℕ) :
    leastGap n = 4*(n:ℝ)*(n-1)+(∑ i : Fin n, min 0 (marginal n i.val))-n*(n-1) := by
  have he (i : Fin n) : ((n-1-i.val:ℕ):ℝ) * (4*((i.val:ℝ)-1)-n) = marginal n i.val := by
    change (cap i : ℝ)*_ = _
    rw [cap_cast]
    rfl
  simp only [leastGap,front,he]

lemma gap_poly (hl : 3 ≤ n) :
    6 * leastGap n = sixGap n ((n+3)/4 : ℕ) := by
  let t := (n+3)/4
  have ht : t < n := by unfold t; omega
  have he (i : Fin n) : min 0 (marginal n i.val) = truncated n t i := by
    have hc : 0 ≤ (n:ℝ)-1-i.val := by rw [← cap_cast]; exact Nat.cast_nonneg _
    unfold truncated marginal
    split
    next hi =>
      have hb : 4*(i.val:ℝ) ≤ (n:ℝ)+3 := by
        exact_mod_cast (show 4*i.val ≤ n+3 by unfold t at hi; omega)
      exact min_eq_right (mul_nonpos_of_nonneg_of_nonpos hc (by linarith))
    next hi =>
      have hb : (n:ℝ)+4 ≤ 4*(i.val:ℝ) := by
        exact_mod_cast (show n+4 ≤ 4*i.val by unfold t at hi; omega)
      exact min_eq_left (mul_nonneg hc (by linarith))
  rw [gap_formula]
  simp_rw [he]
  exact truncation ht

lemma positive_gap (hl : 3 ≤ n) (hu : n < 12) : 0 < leastGap n := by
  have he := gap_poly hl
  interval_cases n <;> norm_num [sixGap] at he <;> linarith

lemma negative_gap (hl : 12 ≤ n) : leastGap n < 0 := by
  have he := truncation (show 3 < n by omega)
  have h0 (i : Fin n) : min 0 (marginal n i.val) ≤ truncated n 3 i := by
    unfold truncated
    split
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hh := sum_le_sum (s := univ) fun i _ => h0 i
  have hn : 12 ≤ (n:ℝ) := by exact_mod_cast hl
  rw [gap_formula]
  have hx : sixGap n 3 < 0 := by
    unfold sixGap
    nlinarith only [hn,sq_nonneg ((n:ℝ)-12)]
  norm_num only [Nat.cast_ofNat] at he
  linarith only [he,hx,hh]

theorem solution : TreeBroomTarget := by
  intro n hl
  refine ⟨realizations hl,handle_exists hl,fourth hl,gap_poly hl,
    positive_gap hl,negative_gap,?_⟩
  intro V _ _ _ hn G _ h r
  obtain ⟨a,hp⟩ := sorted_profile h hn r
  obtain ⟨hlower,hupper⟩ := depth_bounds h hn hl hp
  refine ⟨⟨a,hp,(profile_counts h hn hp).1,hlower,hupper,?_⟩,
    fun _ _ => fan_iff h hn hp,support h hn hl hp,
    fun _ ht _ => leaf_extrema h hn hl hp ht⟩
  intro k x hv hh
  exact stability h hn hp hv hh

end
end TreeBroom
