module

public import TreeRelease.Target
import Mathlib.Tactic

@[expose] public section

namespace TreeRelease
noncomputable section
open PoreCriterion SimpleGraph Finset

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {T : Weights V}
  {i j r : V}

local notation "N" => (Fintype.card V : ℝ)

/- First, the pendant-edge identity needs no global restriction on cycles. -/

omit [Nonempty V] in
lemma network (h : G.Connected) : Network (rates G) := by
  refine ⟨fun i j => by unfold rates; split <;> norm_num,
    fun i j => by simp only [rates,adj_comm (G := G) (u := i) (v := j)], ?_⟩
  intro s hs hn
  obtain ⟨x,hx⟩ := hs
  by_contra! hbad
  have persist {u v} (hu : u ∈ s) (e : G.Adj u v) : v ∈ s := by
    by_contra hv
    have t := hbad u hu v hv
    norm_num [rates,e] at t
  apply hn
  apply eq_univ_of_forall
  intro y
  have p := (G.reachable_iff_reflTransGen x y).mp (h x y)
  induction p with
  | refl => exact hx
  | tail _ e ih => exact persist ih e

omit [Nonempty V] [DecidableEq V] in
lemma leaf_unique (h : LeafEdge G i j) (k : V) (hk : G.Adj i k) : k = j := by
  obtain ⟨v,_,hv⟩ := degree_eq_one_iff_existsUnique_adj.mp h.1
  exact (hv k hk).trans (hv j h.2).symm

omit [Nonempty V] [DecidableEq V] in
lemma leaf_lap (h : LeafEdge G i j) (f : Vec V) :
    lap (rates G) f i = f i - f j := by
  unfold lap
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp [rates,h.2]
  · intro k _ hk
    simp [rates,show ¬G.Adj i k from fun he => hk (leaf_unique h k he)]

omit [Nonempty V] in
lemma leaf_diff (hc : G.Connected) (ht : Response (rates G) (fun _ => 1) T)
    (h : LeafEdge G i j) (u : V) :
    T u i - T u j = 1 - (if u=i then N else 0) := by
  rw [← leaf_lap h,grounding (network hc) (ht u)]
  simp [eq_comm]

lemma leaf_score (hc : G.Connected) (ht : Response (rates G) (fun _ => 1) T)
    (h : LeafEdge G i j) :
    score T i - score T j = 3*scale T - N * readAt T i - N*(N-1) := by
  have step (u : V) :
      T u i * (T u i + readAt T u) - T u j * (T u j + readAt T u) =
      2*T u i + readAt T u - 1 -
      (if u=i then N * readAt T i + N*(N-2) else 0) := by
    have hd := leaf_diff hc ht h u
    by_cases hu : u=i
    · subst u
      have hz := (ht i).1 i (mem_singleton_self _)
      rw [ite_eq_left rfl,hz] at hd
      rw [ite_eq_left rfl,hz,show T i j = N-1 by linarith]
      ring
    · rw [ite_eq_right hu] at hd
      rw [ite_eq_right hu,show T u j = T u i - 1 by linarith]
      ring
  unfold score
  rw [← sum_sub_distrib]
  simp_rw [step]
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,kemeny (network hc) ht]
  simp only [const_sum,sum_ite_eq',mem_univ,ite_true]
  unfold scale
  ring

lemma move_mass (i j : V) {K t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ K/N) :
    Mass (moved i j K t) K := by
  constructor
  · intro u
    unfold moved
    split_ifs <;> linarith
  · unfold moved
    rw [sum_sub_distrib,sum_add_distrib,const_sum,mul_div_cancel₀ _ (order_pos V).ne']
    simp

def shift (i j : V) (K t : ℝ) : Vec V :=
  fun u => moved i j K t u - uniform V K u

omit [Nonempty V] in
lemma shift_eq (i j : V) (K t : ℝ) (u : V) :
    shift i j K t u = (if u=j then t else 0) - (if u=i then t else 0) := by
  unfold shift moved uniform
  ring

omit [Nonempty V] in
lemma shift_zero (i j : V) (K t : ℝ) :
    ∑ u, shift i j K t u = 0 := by
  simp [shift_eq,sum_sub_distrib]

omit [Nonempty V] in
lemma pair_shift (f : Vec V) (i j : V) (K t : ℝ) :
    pair f (shift i j K t) = f j*t - f i*t := by
  simp [pair,shift_eq,mul_sub,mul_ite,sum_sub_distrib]

lemma green_shift (hc : G.Connected) (ht : Response (rates G) (fun _ => 1) T)
    (h : LeafEdge G i j) (K t : ℝ) (u : V) :
    act T (shift i j K t) u = t/N - (if u=i then t else 0) := by
  rw [act_eval,shift_zero,pair_shift]
  have hd := leaf_diff hc ht h u
  have hn := (order_pos V).ne'
  by_cases hu : u=i
  · rw [ite_eq_left hu] at hd ⊢
    field_simp
    linear_combination t*hd
  · rw [ite_eq_right hu] at hd ⊢
    field_simp
    linear_combination t*hd

lemma shift_cost (hc : G.Connected) (ht : Response (rates G) (fun _ => 1) T)
    (h : LeafEdge G i j) (K t : ℝ) :
    curvature (rates G) T (act T (shift i j K t)) =
      (2/N^2) * ((scale T + N - 1)*t^2) := by
  let d := act T (shift i j K t)
  have di : d i = t/N-t := by simp [d,green_shift hc ht h]
  have dj : d j = t/N := by simp [d,green_shift hc ht h,h.2.ne.symm]
  have h0 : (∑ u, d u) = 0 := act_zero (network hc) ht _
  have hp : lap (rates G) d = shift i j K t := by
    funext k
    simp [d,act_lap (network hc) ht,shift_zero]
  have he : energy (rates G) d = t^2 := by
    rw [energy,hp,pair_shift,dj,di]
    ring
  have hh : pair d d = 0*(t/N)-d i*t := by
    unfold pair
    conv_lhs => arg 2; ext k; rhs; rw [show d k = _ from green_shift hc ht h K t k]
    simp only [mul_sub,mul_ite,mul_zero,sum_sub_distrib,← sum_mul,h0]
    simp
  change (2/N^2)*(scale T*energy (rates G) d + N*pair d d) = _
  rw [he,hh,di]
  congr 1
  field_simp [(order_pos V).ne']
  ring

lemma pendant : PendantTransfer := by
  intro V _ _ _ G _ hc T ht n i j h
  refine ⟨leaf_score hc ht h,?_⟩
  intro β K t _ hK ht0 ht1
  have hx := uniform_mass V hK
  have hy := move_mass i j ht0 ht1
  refine ⟨hy,?_⟩
  intro X U Y Z hX hY
  rw [variance_delta (network hc) ht hK hx hy hX hY,
    ← moment_offset (network hc) ht hx hy hX hY]
  change 2/n^2 * pair (price T K (uniform V K)) (shift i j K t) +
    curvature (rates G) T (act T (shift i j K t)) = _
  rw [pair_shift,flat_price,flat_price,shift_cost hc ht h]
  dsimp only [n]
  ring

/- Rooting uses ordinary graph distance. The degree sum identifies all neighbours. -/

structure Rooted (G : SimpleGraph V) (r : V) where
  up : V → V
  fixed : up r = r
  edge : ∀ i, i ≠ r → G.Adj i (up i)
  step : ∀ i, i ≠ r → G.dist i r = G.dist (up i) r + 1

omit [Fintype V] [Nonempty V] [DecidableEq V] [DecidableRel G.Adj] in
lemma lower_neighbour (h : G.Connected) (hi : i ≠ r) :
    ∃ j, G.Adj i j ∧ G.dist i r = G.dist j r + 1 := by
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist i r
  cases p with
  | nil => exact (hi rfl).elim
  | @cons a b c e q =>
    refine ⟨b,e,?_⟩
    have ht := h.dist_triangle (u := i) (v := b) (w := r)
    rw [dist_eq_one_iff_adj.mpr e] at ht
    rw [Walk.length_cons] at hp
    have := dist_le q
    omega

omit [Fintype V] [Nonempty V] [DecidableEq V] [DecidableRel G.Adj] in
lemma rooted (h : G.Connected) (r : V) : Nonempty (Rooted G r) := by
  have prev (i : V) : ∃ j, (i=r → j=r) ∧
      (i ≠ r → G.Adj i j ∧ G.dist i r = G.dist j r + 1) := by
    by_cases hi : i = r
    · exact ⟨r,fun _ => rfl,fun hn => (hn hi).elim⟩
    obtain ⟨j,hj⟩ := lower_neighbour h hi
    exact ⟨j,fun he => (hi he).elim,fun _ => hj⟩
  choose p hp using prev
  exact ⟨⟨p,(hp r).1 rfl,fun i hi => ((hp i).2 hi).1,fun i hi => ((hp i).2 hi).2⟩⟩

def branches (r : V) := univ.erase r
omit [Nonempty V] in
@[simp] lemma mem_branches : i ∈ branches r ↔ i ≠ r := by simp [branches]
omit [Nonempty V] in
lemma branch_count (r : V) : (branches r).card + 1 = Fintype.card V := by
  simpa [branches] using card_erase_add_one (mem_univ r)
omit [Nonempty V] in
lemma count_real (r : V) : ((branches r).card : ℝ) = N - 1 := by
  have h : ((branches r).card : ℝ) + 1 = N := by exact_mod_cast branch_count r
  linarith

namespace Rooted

variable (q : Rooted G r)

def sons (i : V) := (branches r).filter fun j => q.up j = i

omit [Nonempty V] [DecidableRel G.Adj] in
@[simp] lemma mem_sons : j ∈ q.sons i ↔ j ≠ r ∧ q.up j = i := by simp [sons]
omit [Nonempty V] [DecidableRel G.Adj] in
lemma son_step (h : j ∈ q.sons i) : G.dist j r = G.dist i r + 1 := by
  obtain ⟨hj,e⟩ := (q.mem_sons).mp h
  rw [q.step j hj,e]

omit [Nonempty V] [DecidableRel G.Adj] in
lemma up_not_son (i : V) : q.up i ∉ q.sons i := by
  intro h
  have e := q.son_step h
  by_cases hi : i=r
  · subst i
    rw [q.fixed] at e
    omega
  have := q.step i hi
  omega

omit [Nonempty V] [DecidableRel G.Adj] in
lemma sum_sons {A : Type} [AddCommMonoid A] (f : V → A) :
    (∑ i, ∑ j ∈ q.sons i, f j) = ∑ j ∈ branches r, f j := by
  simp only [sons,sum_filter]
  rw [sum_comm]
  simp

def localSet (i : V) : Finset V :=
  if i = r then q.sons i else insert (q.up i) (q.sons i)

omit [Nonempty V] in
lemma local_subset (i : V) : q.localSet i ⊆ G.neighborFinset i := by
  intro u hu
  apply (G.mem_neighborFinset i u).mpr
  have hs (h : u ∈ q.sons i) : G.Adj i u := by
    obtain ⟨hu',e⟩ := q.mem_sons.mp h
    rw [← e]
    exact (q.edge u hu').symm
  rw [localSet] at hu
  split at hu
  · exact hs hu
  next hi =>
    rcases mem_insert.mp hu with he | h
    · rw [he]
      exact q.edge i hi
    · exact hs h

omit [Nonempty V] [DecidableRel G.Adj] in
lemma local_card (i : V) : (q.localSet i).card =
    (q.sons i).card + if i=r then 0 else 1 := by
  unfold localSet
  split <;> simp [q.up_not_son]

omit [Nonempty V] in
lemma local_eq (h : G.IsTree) (i : V) : q.localSet i = G.neighborFinset i := by
  have hs : (∑ u, (q.sons u).card) = (branches r).card := by
    simpa using q.sum_sons (fun _ => (1 : ℕ))
  have h1 : (∑ u : V, if u=r then 0 else 1) = (branches r).card := by
    have ch : branches r = univ.filter (fun u => u ≠ r) := by ext; simp
    rw [ch, show (univ.filter fun u : V => u ≠ r).card =
      ∑ _u ∈ univ.filter (fun u : V => u ≠ r), (1 : ℕ) by simp, sum_filter]
    exact sum_congr rfl fun u _ => by simp
  have hl : (∑ u, (q.localSet u).card) = ∑ u, G.degree u := by
    simp_rw [q.local_card]
    rw [sum_add_distrib, hs, h1, G.sum_degrees_eq_twice_card_edges]
    have := h.card_edgeFinset
    have := branch_count r
    omega
  have hb (u : V) : (q.localSet u).card ≤ G.degree u := card_le_card (q.local_subset u)
  apply eq_of_subset_of_card_le (q.local_subset i)
  change G.degree i ≤ _
  by_contra! hh
  exact (sum_lt_sum (fun u _ => hb u) ⟨i,mem_univ _,hh⟩).ne hl

omit [Nonempty V] in
lemma valence (h : G.IsTree) (i : V) :
    G.degree i = (q.sons i).card + if i=r then 0 else 1 := by
  rw [← card_neighborFinset_eq_degree,← q.local_eq h,q.local_card]

omit [Nonempty V] in
lemma son_deg (h : G.IsTree) (hi : i ≠ r) :
    G.degree i = (q.sons i).card + 1 := by rw [q.valence h,ite_eq_right hi]

omit [Nonempty V] in
lemma leaf_iff (h : G.IsTree) (hi : i ≠ r) :
    G.degree i = 1 ↔ q.sons i = ∅ := by simp [q.son_deg h hi]

def flow (f : Vec V) : Vec V := fun i => f i - f (q.up i)

omit [Nonempty V] in
lemma lap_flow (h : G.IsTree) (f : Vec V) (i : V) :
    lap (rates G) f i = q.flow f i - ∑ j ∈ q.sons i, q.flow f j := by
  have he : lap (rates G) f i = ∑ j ∈ G.neighborFinset i, (f i - f j) := by
    have hm : G.neighborFinset i = univ.filter (fun j => G.Adj i j) := by ext; simp
    rw [hm,sum_filter]
    simp [lap,rates,ite_mul]
  have hs : (∑ j ∈ q.sons i, (f i - f j)) = -∑ j ∈ q.sons i, q.flow f j := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [flow,(q.mem_sons.mp hj).2]
    ring
  rw [he,← q.local_eq h,localSet]
  split
  next hi =>
    subst i
    rw [hs,flow,q.fixed]
    ring
  · rw [sum_insert (q.up_not_son _),hs,flow]
    ring

omit [Nonempty V] in
lemma green_sum (h : G.IsTree) (f g : Vec V) :
    pair g (lap (rates G) f) = ∑ i ∈ branches r, q.flow g i * q.flow f i := by
  have hs : (∑ i, g i * ∑ j ∈ q.sons i, q.flow f j) =
      ∑ i ∈ branches r, g (q.up i) * q.flow f i := by
    rw [← q.sum_sons]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j hj => by rw [(q.mem_sons.mp hj).2]
  have ha : (∑ i, g i * q.flow f i) =
      ∑ i ∈ branches r, g i * q.flow f i := by
    rw [branches,← sum_erase_add _ _ (mem_univ r)]
    simp [flow,q.fixed]
  unfold pair
  simp_rw [q.lap_flow h,mul_sub]
  rw [sum_sub_distrib,hs,ha,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold flow; ring

/- Every subtree size is a potential drop. Source defects are nonnegative
and propagate toward the root. No distance or resistance formula is assumed. -/

def size (T : Weights V) (i : V) : ℝ :=
  q.flow (T r) i + if i=r then N else 0

def defect (T : Weights V) (u i : V) : ℝ :=
  q.size T i - q.flow (T u) i

omit [Nonempty V] [DecidableRel G.Adj] in
lemma root_size : q.size T r = N := by simp [size, flow,q.fixed]
omit [Nonempty V] [DecidableRel G.Adj] in
lemma root_defect (u : V) : q.defect T u r = N := by simp [defect,q.root_size,flow,q.fixed]
omit [Nonempty V] [DecidableRel G.Adj] in
lemma size_eq (hi : i ≠ r) : q.size T i = T r i - T r (q.up i) := by
  simp [size,hi,flow]

omit [Nonempty V] in
lemma split_size (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T) (i : V) :
    q.size T i = 1 + ∑ j ∈ q.sons i, q.size T j := by
  have he := grounding (network h.connected) (ht r) i
  rw [q.lap_flow h,const_sum,mul_one] at he
  have hh : (∑ j ∈ q.sons i, q.size T j) = ∑ j ∈ q.sons i, q.flow (T r) j :=
    sum_congr rfl fun j hj => by simp [size,(q.mem_sons.mp hj).1]
  rw [hh,size]
  linarith

omit [Nonempty V] in
lemma split_defect (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (u i : V) :
    q.defect T u i = (if i=u then N else 0) + ∑ j ∈ q.sons i, q.defect T u j := by
  have he := grounding (network h.connected) (ht u) i
  rw [q.lap_flow h,const_sum,mul_one] at he
  simp only [defect,sum_sub_distrib]
  linarith only [he,q.split_size h ht i]

omit [Nonempty V] [DecidableRel G.Adj] in
lemma from_tips {P : V → Prop}
    (step : ∀ v, (∀ w ∈ q.sons v, P w) → P v) (v : V) : P v := by
  classical
  by_contra hv
  obtain ⟨u,hu,hmax⟩ := exists_max_image (univ.filter fun w => ¬P w)
    (fun w => G.dist w r) ⟨v, by simp [hv]⟩
  apply (mem_filter.mp hu).2
  apply step u
  intro w hw
  by_contra hn
  have he : G.dist w r ≤ G.dist u r := hmax w (by simp [hn])
  have := q.son_step hw
  omega

omit [Nonempty V] [DecidableEq V] [DecidableRel G.Adj] in
lemma from_root {P : V → Prop} (base : P r)
    (step : ∀ v, v ≠ r → P (q.up v) → P v) (v : V) : P v := by
  classical
  by_contra hv
  obtain ⟨u,hu,hmin⟩ := exists_min_image (univ.filter fun w => ¬P w)
    (fun w => G.dist w r) ⟨v, by simp [hv]⟩
  have hh := (mem_filter.mp hu).2
  have hr : u ≠ r := fun e => hh (e.symm ▸ base)
  apply hh
  apply step u hr
  by_contra hn
  have he : G.dist u r ≤ G.dist (q.up u) r := hmin _ (by simp [hn])
  have := q.step u hr
  omega

omit [Nonempty V] in
lemma one_size (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T) (i : V) :
    1 ≤ q.size T i := by
  apply q.from_tips (P := fun v => 1 ≤ q.size T v) _ i
  intro v ih
  rw [q.split_size h ht v]
  exact le_add_of_nonneg_right (sum_nonneg fun j hj => le_trans zero_le_one (ih j hj))

omit [Nonempty V] in
lemma size_child (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hj : j ∈ q.sons i) : q.size T j ≤ q.size T i - 1 := by
  rw [q.split_size h ht i,add_sub_cancel_left]
  exact single_le_sum (f := q.size T) (fun k _ => zero_le_one.trans (q.one_size h ht k)) hj

omit [Nonempty V] [DecidableRel G.Adj] in
lemma member_up (hi : i ≠ r) : i ∈ q.sons (q.up i) := q.mem_sons.mpr ⟨hi,rfl⟩

omit [Nonempty V] in
lemma upper_size (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hi : i ≠ r) : q.size T i ≤ N-1 := by
  have hh : ∀ v, q.size T v ≤ N := by
    apply q.from_root (P := fun v => q.size T v ≤ N)
    · exact q.root_size.le
    · intro v hv ih
      linarith only [ih,q.size_child h ht (q.member_up hv)]
  linarith only [hh (q.up i),q.size_child h ht (q.member_up hi)]

omit [Nonempty V] in
lemma zero_defect (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (u i : V) : 0 ≤ q.defect T u i := by
  apply q.from_tips (P := fun v => 0 ≤ q.defect T u v) _ i
  intro v ih
  rw [q.split_defect h ht u v]
  exact add_nonneg (by split <;> positivity) (sum_nonneg ih)

omit [Nonempty V] in
lemma upper_defect (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (u i : V) : q.defect T u i ≤ N := by
  apply q.from_root (P := fun v => q.defect T u v ≤ N) _ _ i
  · exact (q.root_defect u).le
  intro v hv ih
  change q.defect T u (q.up v) ≤ N at ih
  rw [q.split_defect h ht u (q.up v)] at ih
  have hs := single_le_sum (f := q.defect T u) (fun k _ => q.zero_defect h ht u k)
    (q.member_up hv)
  split at ih <;> linarith only [hs,ih,show 0 ≤ N by positivity]

omit [Nonempty V] in
lemma edge_drop (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hi : i ≠ r) :
    T i (q.up i) = N-q.size T i ∧ T (q.up i) i = q.size T i := by
  have a := q.upper_defect h ht i i
  have b := q.split_defect h ht i i
  rw [ite_eq_left rfl] at b
  have c : 0 ≤ ∑ v ∈ q.sons i, q.defect T i v :=
    sum_nonneg fun k _ => q.zero_defect h ht i k
  have d := q.upper_defect h ht (q.up i) (q.up i)
  rw [q.split_defect h ht (q.up i) (q.up i), ite_eq_left rfl] at d
  have e := single_le_sum (f := q.defect T (q.up i))
    (fun k _ => q.zero_defect h ht (q.up i) k) (q.member_up hi)
  have h1 : q.defect T i i = N := by linarith only [a,b,c]
  have h2 : q.defect T (q.up i) i = 0 := by
    linarith only [d,e,q.zero_defect h ht (q.up i) i]
  rw [defect,flow,(ht i).1 i (mem_singleton_self _)] at h1
  rw [defect,flow,(ht (q.up i)).1 (q.up i) (mem_singleton_self _)] at h2
  constructor <;> linarith only [h1,h2]

lemma read_step (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T) (hi : i ≠ r) :
    readAt T i - readAt T (q.up i) = N-2*q.size T i := by
  obtain ⟨hu,hv⟩ := q.edge_drop h ht hi
  have e := green_symm (network h.connected) ht i (q.up i)
  unfold green at e
  have he := (div_left_inj₀ (order_pos V).ne').mp e
  linarith only [hu,hv,he]

include q in
lemma distance (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T) (i : V) :
    2*T r i + readAt T i - readAt T r = N * G.dist i r := by
  apply q.from_root (P := fun v => 2*T r v + readAt T v - readAt T r = N * G.dist v r) _ _ i
  · simp [(ht r).1 r (mem_singleton_self _)]
  intro v hv ih
  rw [q.step v hv,Nat.cast_add,Nat.cast_one]
  have he := q.read_step h ht hv
  rw [q.size_eq hv] at he
  linarith only [ih,he]

end Rooted

lemma commute (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T) (i j : V) :
    T i j + T j i = N * G.dist i j := by
  obtain ⟨p⟩ := rooted h.connected i
  obtain ⟨q⟩ := rooted h.connected j
  have he := p.distance h ht j
  rw [dist_comm] at he
  linarith only [he,q.distance h ht i]

omit [DecidableEq V] in
lemma row_sum (T : Weights V) (i : V) : ∑ j, T i j = N * readAt T i := by
  rw [readAt,mul_div_cancel₀ _ (order_pos V).ne']

lemma read_dist (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T) (i : V) :
    N * readAt T i = N * transmission G i - scale T := by
  have he := sum_congr (s₁ := univ) rfl (fun j _ => commute h ht i j)
  rw [sum_add_distrib,row_sum,kemeny (network h.connected) ht,← mul_sum] at he
  exact eq_sub_of_add_eq he

lemma scale_wiener (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T) :
    scale T = wiener G := by
  have he := sum_congr (s₁ := univ) rfl (fun i _ => read_dist h ht i)
  rw [← mul_sum,sum_sub_distrib,← mul_sum,const_sum] at he
  change N * scale T = _ at he
  apply mul_left_cancel₀ (order_pos V).ne'
  unfold wiener
  linarith only [he]

lemma read_wiener (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T) (i : V) :
    N * readAt T i = N * transmission G i - wiener G := by
  rw [read_dist h ht,scale_wiener h ht]

lemma leaf_formula (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (he : LeafEdge G i j) :
    score T i - score T j = 4*wiener G - N * transmission G i - N*(N-1) := by
  rw [leaf_score h.connected ht he, scale_wiener h ht,read_wiener h ht]
  ring

namespace Rooted

variable (q : Rooted G r)

lemma trans_step (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hi : i ≠ r) :
    transmission G i - transmission G (q.up i) = N-2*q.size T i := by
  rw [← q.read_step h ht hi]
  apply mul_left_cancel₀ (order_pos V).ne'
  rw [mul_sub,mul_sub,read_dist h ht,read_dist h ht]
  ring

omit [Nonempty V] in
lemma lap_pair (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (f : Vec V) :
    pair f (lap (rates G) (T r)) = (∑ i, f i) - f r*N := by
  rw [adjoint (network h.connected),ground_pair (network h.connected) (ht r)]
  simp [pair]

omit [Nonempty V] in
lemma total_size (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T) :
    ∑ i ∈ branches r, q.size T i = transmission G r := by
  let f : Vec V := fun i => G.dist i r
  have e := q.green_sum h (T r) f
  rw [lap_pair h ht] at e
  have hs : (∑ i, f i) = transmission G r := by
    exact sum_congr rfl fun i _ => by simp [f,dist_comm (G := G) (u := r) (v := i)]
  rw [hs,show f r = 0 by simp [f],zero_mul,sub_zero] at e
  rw [e]
  refine sum_congr rfl fun i hi => ?_
  have hn := mem_branches.mp hi
  rw [q.size_eq hn,flow,flow]
  simp [f,q.step i hn]

lemma total_cross (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T) :
    ∑ i ∈ branches r, q.size T i * (N-q.size T i) = wiener G := by
  have e := q.green_sum h (T r) (T r)
  rw [lap_pair h ht,row_sum,(ht r).1 r (mem_singleton_self _),zero_mul,sub_zero,
    read_wiener h ht] at e
  have hs : (∑ i ∈ branches r, q.size T i * q.size T i) =
      N * transmission G r - wiener G := by
    rw [e]
    exact sum_congr rfl fun i hi => by rw [q.size_eq (mem_branches.mp hi),flow]
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← sum_mul,q.total_size h ht,hs]
  ring

lemma slack_total (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T) (d : ℝ) :
    (∑ i ∈ branches r, (transmission G i + (q.size T i-1)*(N-q.size T i) - d)) =
      3*wiener G - N*(N-1) - (N-1)*d := by
  have hs : (∑ i ∈ branches r, transmission G i) = 2*wiener G - transmission G r := by
    unfold wiener branches
    linarith only [sum_erase_add univ (transmission G) (mem_univ r)]
  have he (i : V) :
      (q.size T i-1)*(N-q.size T i) = q.size T i*(N-q.size T i) - N + q.size T i := by ring
  simp_rw [he]
  rw [sum_sub_distrib,sum_add_distrib,hs,sum_add_distrib,sum_sub_distrib,
    q.total_cross h ht,q.total_size h ht,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    count_real]
  ring

/- Work at a minimum-transmission vertex. Its outward edge sizes are at
most n/2. The same bound propagates down the tree. -/

lemma half_size (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hm : ∀ v, transmission G r ≤ transmission G v) (hi : i ≠ r) :
    2*q.size T i ≤ N := by
  suffices ∀ v, v ≠ r → 2*q.size T v ≤ N from this i hi
  apply q.from_root (P := fun v => v ≠ r → 2*q.size T v ≤ N)
  · exact fun e => (e rfl).elim
  intro v hv ih _
  by_cases hp : q.up v = r
  · have he := q.trans_step h ht hv
    rw [hp] at he
    linarith only [hm v,he]
  · linarith only [ih hp,q.size_child h ht (q.member_up hv)]

include q in
lemma no_root_leaf (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hn : 3 ≤ N) (hm : ∀ v, transmission G r ≤ transmission G v) :
    G.degree r ≠ 1 := by
  intro e
  rw [q.valence h,ite_eq_left rfl,add_zero] at e
  obtain ⟨v,hv⟩ := card_eq_one.mp e
  have hs := q.split_size h ht r
  have hu := q.half_size h ht hm (q.mem_sons.mp (show v ∈ q.sons r by simp [hv])).1
  rw [hv,sum_singleton,q.root_size] at hs
  linarith

omit [Nonempty V] in
lemma one_iff_leaf (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hi : i ≠ r) : q.size T i = 1 ↔ G.degree i = 1 := by
  rw [q.leaf_iff h hi,q.split_size h ht i]
  constructor
  · intro e
    by_contra hn
    obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr hn
    have hu := single_le_sum (f := q.size T) (fun u _ => zero_le_one.trans (q.one_size h ht u)) hv
    linarith only [e,hu,q.one_size h ht v]
  · intro e
    simp [e]

omit [Fintype V] [Nonempty V] [DecidableEq V] [DecidableRel G.Adj] in
lemma center_step (hc : G.Connected) (e : G.Adj i r) : q.up i = r := by
  have h := q.step i e.ne
  rw [dist_eq_one_iff_adj.mpr e] at h
  exact hc.dist_eq_zero_iff.mp (by omega)

include q in
omit [Nonempty V] in
lemma star_tips (h : G.IsTree) (ha : ∀ v, v ≠ r → G.Adj v r)
    (hi : i ≠ r) : G.degree i = 1 := by
  rw [q.leaf_iff h hi]
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hne,hp⟩ := q.mem_sons.mp hv
  exact hi (hp.symm.trans (q.center_step h.connected (ha v hne)))

include q in
lemma star_distance (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (ha : ∀ v, v ≠ r → G.Adj v r) : wiener G = (N-1)^2 := by
  rw [← q.total_cross h ht]
  calc
    _ = ∑ _i ∈ branches r, (N-1) := by
      refine sum_congr rfl fun i hi => ?_
      have he := mem_branches.mp hi
      rw [(q.one_iff_leaf h ht he).mpr (q.star_tips h ha he)]
      ring
    _ = _ := by rw [sum_const,nsmul_eq_mul,count_real]; ring

include q in
lemma star_lower (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hn : 3 ≤ N) (hm : ∀ v, transmission G r ≤ transmission G v) :
    (N-1)^2 ≤ wiener G ∧ (wiener G = (N-1)^2 → IsStar G) := by
  let f := fun v => (q.size T v - 1)*(N-1-q.size T v)
  have hf (v) (hv : v ∈ branches r) : 0 ≤ f v :=
    mul_nonneg (sub_nonneg.mpr (q.one_size h ht v))
      (sub_nonneg.mpr (q.upper_size h ht (mem_branches.mp hv)))
  have he : (∑ v ∈ branches r, f v) = wiener G - (N-1)^2 := by
    rw [← q.total_cross h ht]
    have ee : (N-1)^2 = ∑ _v ∈ branches r, (N-1) := by
      rw [sum_const,nsmul_eq_mul,count_real]; ring
    rw [ee,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold f; ring
  refine ⟨sub_nonneg.mp (he ▸ sum_nonneg hf),?_⟩
  intro hw
  rw [hw,sub_self] at he
  have hall (v) (hv : v ≠ r) : q.sons v = ∅ := by
    have h0 := (sum_eq_zero_iff_of_nonneg hf).mp he v (mem_branches.mpr hv)
    have hp : 0 < N-1-q.size T v := by linarith only [hn,q.half_size h ht hm hv]
    have hx := (mul_eq_zero.mp h0).resolve_right hp.ne'
    exact (q.leaf_iff h hv).mp ((q.one_iff_leaf h ht hv).mp (sub_eq_zero.mp hx))
  refine ⟨r,?_⟩
  intro v hv
  have hp : q.up v = r := by
    by_contra en
    have he' := q.member_up hv
    rw [hall _ en] at he'
    exact notMem_empty _ he'
  rw [← hp]
  exact q.edge v hv

/- An edge envelope for the smallest transmission at a leaf. -/

def envelope (T : Weights V) (i : V) :=
  transmission G i + (q.size T i-1)*(N-q.size T i)

omit [Nonempty V] in
lemma leaf_value (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hi : i ≠ r) (hl : G.degree i = 1) : q.envelope T i = transmission G i := by
  rw [envelope,(q.one_iff_leaf h ht hi).mpr hl]
  ring

lemma along_edge (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hi : i ≠ r) :
    q.envelope T i =
    transmission G (q.up i) + q.size T i * (N-1-q.size T i) := by
  unfold envelope
  linarith only [q.trans_step h ht hi]

lemma loss (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hj : j ∈ q.sons i) :
    q.envelope T i - q.envelope T j =
    (q.size T i-1-q.size T j) * (N-q.size T i-q.size T j) := by
  obtain ⟨hn,hp⟩ := q.mem_sons.mp hj
  rw [q.along_edge h ht hn,hp,envelope]
  ring

omit [Nonempty V] in
lemma fills (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    {s : Finset V} (hsub : s ⊆ q.sons i) :
    (∑ v ∈ s, q.size T v) = q.size T i - 1 ↔ (q.sons i).card ≤ s.card := by
  rw [q.split_size h ht i,add_sub_cancel_left]
  constructor
  · intro he
    have hs : q.sons i ⊆ s := by
      intro v hv
      by_contra hn
      have ha := sum_sdiff hsub (f := q.size T)
      have hb := single_le_sum (f := q.size T)
        (fun u _ => zero_le_one.trans (q.one_size h ht u)) (mem_sdiff.mpr ⟨hv,hn⟩)
      linarith only [ha,hb,he,q.one_size h ht v]
    exact card_le_card hs
  · intro he
    rw [eq_of_subset_of_card_le hsub he]

omit [Nonempty V] in
lemma only_son (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hj : j ∈ q.sons i) :
    q.size T j = q.size T i-1 ↔ (q.sons i).card ≤ 1 := by
  have hsub : ({j} : Finset V) ⊆ q.sons i := singleton_subset_iff.mpr hj
  simpa using q.fills h ht hsub

omit [Nonempty V] in
lemma two_arms (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hi : i ∈ q.sons r) (hj : j ∈ q.sons r) (hne : i ≠ j) :
    q.size T i + q.size T j = N-1 ↔ G.degree r ≤ 2 := by
  have hsub : ({i,j} : Finset V) ⊆ q.sons r :=
    insert_subset hi (singleton_subset_iff.mpr hj)
  have he := q.fills h ht hsub
  rw [q.valence h r]
  simpa [hne,q.root_size] using he

lemma descending (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hm : ∀ v, transmission G r ≤ transmission G v) (hi : i ≠ r) (hj : j ∈ q.sons i) :
    q.envelope T j ≤ q.envelope T i ∧
    (q.envelope T j = q.envelope T i ↔ G.degree i ≤ 2) := by
  have ha := q.size_child h ht hj
  have hb : 0 < N-q.size T i-q.size T j := by linarith only [ha,q.half_size h ht hm hi]
  constructor
  · apply sub_nonneg.mp
    rw [q.loss h ht hj]
    exact mul_nonneg (sub_nonneg.mpr ha) hb.le
  · rw [eq_comm,← sub_eq_zero,q.loss h ht hj,mul_eq_zero,or_iff_left hb.ne',
      sub_eq_zero,eq_comm,q.only_son h ht hj,q.son_deg h hi]
    omega

lemma below (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hm : ∀ v, transmission G r ≤ transmission G v)
    {d : ℝ} (hd : ∀ v, G.degree v = 1 → d ≤ transmission G v)
    (hi : i ≠ r) : d ≤ q.envelope T i := by
  suffices ∀ v, v ≠ r → d ≤ q.envelope T v from this i hi
  apply q.from_tips (P := fun v => v ≠ r → d ≤ q.envelope T v)
  intro v ih hv
  by_cases he : q.sons v = ∅
  · have hl := (q.leaf_iff h hv).mpr he
    rw [q.leaf_value h ht hv hl]
    exact hd v hl
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr he
  exact (ih u hu (q.mem_sons.mp hu).1).trans (q.descending h ht hm hv hu).1

lemma leaf_bound (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hm : ∀ v, transmission G r ≤ transmission G v)
    {d : ℝ} (hd : ∀ v, G.degree v = 1 → d ≤ transmission G v) :
    (N-1)*d ≤ 3*wiener G - N*(N-1) ∧
    ((N-1)*d = 3*wiener G - N*(N-1) ↔ ∀ v, v ≠ r → q.envelope T v = d) := by
  have h0 (v) (hv : v ∈ branches r) : 0 ≤ q.envelope T v - d :=
    sub_nonneg.mpr (q.below h ht hm hd (mem_branches.mp hv))
  have he : (∑ v ∈ branches r, (q.envelope T v-d)) =
      3*wiener G - N*(N-1) - (N-1)*d := q.slack_total h ht d
  constructor
  · rw [← sub_nonneg,← he]
    exact sum_nonneg h0
  · rw [eq_comm,← sub_eq_zero,← he,sum_eq_zero_iff_of_nonneg h0]
    simp only [mem_branches,sub_eq_zero]

/- Equality propagates along branches without side shoots. -/

def height (T : Weights V) (v : V) : ℝ := G.dist v r + q.size T v - 1

lemma straight_step (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hd : ∀ v, v ≠ r → G.degree v ≤ 2) (hi : i ≠ r) (hj : j ∈ q.sons i) :
    q.height T j = q.height T i ∧ q.envelope T j = q.envelope T i := by
  have hc := hd i hi
  rw [q.son_deg h hi] at hc
  have he := (q.only_son h ht hj).mpr (by omega)
  constructor
  · rw [height,height,q.son_step hj,Nat.cast_add,Nat.cast_one,he]
    ring
  · symm
    apply sub_eq_zero.mp
    rw [q.loss h ht hj,he]
    ring

lemma reach_arm (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hd : ∀ v, v ≠ r → G.degree v ≤ 2) (hi : i ≠ r) :
    ∃ a ∈ q.sons r, q.height T i = q.size T a ∧ q.envelope T i = q.envelope T a := by
  let P := fun v => v ≠ r →
    ∃ a ∈ q.sons r, q.height T v = q.size T a ∧ q.envelope T v = q.envelope T a
  suffices ∀ v, P v from this i hi
  apply q.from_root (P := P)
  · exact fun hn => (hn rfl).elim
  intro v hv ih _
  by_cases hp : q.up v = r
  · refine ⟨v,q.mem_sons.mpr ⟨hv,hp⟩,?_,rfl⟩
    rw [height,q.step v hv,hp,dist_self]
    push_cast
    ring
  obtain ⟨a,ha,h1,h2⟩ := ih hp
  obtain ⟨e1,e2⟩ := q.straight_step h ht hd hp (q.member_up hv)
  exact ⟨a,ha,e1.trans h1,e2.trans h2⟩

lemma arm_value (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hi : i ∈ q.sons r) :
    q.envelope T i = transmission G r + q.size T i * (N-1-q.size T i) := by
  obtain ⟨hne,hp⟩ := q.mem_sons.mp hi
  rw [q.along_edge h ht hne,hp]

lemma arm_tie (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hi : i ∈ q.sons r) (hj : j ∈ q.sons r) :
    q.envelope T i = q.envelope T j ↔ q.size T i = q.size T j ∨ G.degree r ≤ 2 := by
  by_cases hn : i=j
  · simp [hn]
  have he : q.envelope T i - q.envelope T j =
      (q.size T i-q.size T j) * (N-1-(q.size T i+q.size T j)) := by
    rw [q.arm_value h ht hi,q.arm_value h ht hj]
    ring
  rw [← sub_eq_zero,he,mul_eq_zero,sub_eq_zero,sub_eq_zero,
    eq_comm (a := N - 1),q.two_arms h ht hi hj hn]

lemma leaf_arm (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hd : ∀ v, v ≠ r → G.degree v ≤ 2) (hi : i ≠ r) (hl : G.degree i = 1) :
    ∃ a ∈ q.sons r, (G.dist i r : ℝ) = q.size T a ∧ transmission G i = q.envelope T a := by
  obtain ⟨a,ha,h1,h2⟩ := q.reach_arm h ht hd hi
  rw [height,(q.one_iff_leaf h ht hi).mpr hl,add_sub_cancel_right] at h1
  rw [q.leaf_value h ht hi hl] at h2
  exact ⟨a,ha,h1,h2⟩

include q in
lemma leaf_clock (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hd : ∀ v, v ≠ r → G.degree v ≤ 2) (hl : G.degree i = 1) :
    transmission G i = transmission G r + (G.dist i r : ℝ) * (N-1-G.dist i r) := by
  by_cases hi : i=r
  · simp [hi]
  obtain ⟨a,ha,h1,h2⟩ := q.leaf_arm h ht hd hi hl
  rw [h2,h1,q.arm_value h ht ha]

lemma equal_of_tight (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hn : 3 ≤ N) (hm : ∀ v, transmission G r ≤ transmission G v)
    {d : ℝ} (he : ∀ v, v ≠ r → q.envelope T v = d) : EqualArms G := by
  have hd (v : V) (hv : v ≠ r) : G.degree v ≤ 2 := by
    by_cases h0 : q.sons v = ∅
    · rw [(q.leaf_iff h hv).mpr h0]
      omega
    obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr h0
    apply (q.descending h ht hm hv hu).2.mp
    rw [he u (q.mem_sons.mp hu).1,he v hv]
  by_cases hc : G.degree r ≤ 2
  · exact Or.inl fun v => by
      by_cases hv : v=r
      · exact hv.symm ▸ hc
      · exact hd v hv
  refine Or.inr ⟨r,hd,?_⟩
  intro v w hv hw
  have hr := q.no_root_leaf h ht hn hm
  have hv' : v ≠ r := fun e => hr (e ▸ hv)
  have hw' : w ≠ r := fun e => hr (e ▸ hw)
  obtain ⟨a,ha,ed,_⟩ := q.leaf_arm h ht hd hv' hv
  obtain ⟨b,hb,ef,_⟩ := q.leaf_arm h ht hd hw' hw
  have hab := (q.arm_tie h ht ha hb).mp
    ((he a (q.mem_sons.mp ha).1).trans (he b (q.mem_sons.mp hb).1).symm)
  exact_mod_cast ed.trans ((hab.resolve_right hc).trans ef.symm)

lemma envelopes_equal (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hd : ∀ v, v ≠ r → G.degree v ≤ 2)
    {d : ℝ} (he : ∀ v, G.degree v = 1 → transmission G v = d) :
    ∀ v, v ≠ r → q.envelope T v = d := by
  apply q.from_tips (P := fun v => v ≠ r → q.envelope T v = d)
  intro v ih hv
  by_cases h0 : q.sons v = ∅
  · have hl := (q.leaf_iff h hv).mpr h0
    rw [q.leaf_value h ht hv hl,he v hl]
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr h0
  rw [← (q.straight_step h ht hd hv hu).2]
  exact ih u hu (q.mem_sons.mp hu).1

include q in
lemma tight_of_tips (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hd : ∀ v, v ≠ r → G.degree v ≤ 2)
    {d : ℝ} (he : ∀ v, G.degree v = 1 → transmission G v = d) :
    (N-1)*d = 3*wiener G - N*(N-1) := by
  have hh := q.envelopes_equal h ht hd he
  have hs := q.slack_total h ht d
  have hz : (∑ v ∈ branches r, (q.envelope T v - d)) = 0 :=
    sum_eq_zero fun v hv => sub_eq_zero.mpr (hh v (mem_branches.mp hv))
  unfold envelope at hz
  linarith only [hz,hs]

include q in
lemma tight_of_shape (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hn : 3 ≤ N) (hm : ∀ v, transmission G r ≤ transmission G v)
    (hl : G.degree i = 1) (he : EqualArms G) :
    (N-1)*transmission G i = 3*wiener G - N*(N-1) := by
  rcases he with ha | ⟨u,hd,hc⟩
  · have hd : ∀ v, v ≠ r → G.degree v ≤ 2 := fun v _ => ha v
    apply q.tight_of_tips h ht hd
    intro v hv
    have hr := q.no_root_leaf h ht hn hm
    obtain ⟨a,h1,_,h2⟩ := q.leaf_arm h ht hd (show v ≠ r from fun e => hr (e ▸ hv)) hv
    obtain ⟨b,h3,_,h4⟩ := q.leaf_arm h ht hd (show i ≠ r from fun e => hr (e ▸ hl)) hl
    rw [h2,h4]
    exact (q.arm_tie h ht h1 h3).mpr (Or.inr (ha r))
  · obtain ⟨p⟩ := rooted h.connected u
    apply p.tight_of_tips h ht hd
    intro v hv
    rw [p.leaf_clock h ht hd hv,p.leaf_clock h ht hd hl,hc v i hv hl]

end Rooted

/- Sharp consequences for the score and the design. -/

lemma least_leaf (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hn : 3 ≤ N) :
    ∃ i j, LeafEdge G i j ∧ ∀ v, G.degree v = 1 → transmission G i ≤ transmission G v := by
  obtain ⟨r⟩ := (inferInstance : Nonempty V)
  obtain ⟨q⟩ := rooted h.connected r
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun i => G.dist i r) ⟨r,mem_univ _⟩
  have he : q.sons v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have h1 : G.dist w r ≤ G.dist v r := hv w (mem_univ _)
    have h2 := q.son_step hw
    omega
  have hr : v ≠ r := by
    intro e
    subst v
    have hh := q.split_size h ht r
    rw [he,sum_empty,q.root_size] at hh
    linarith
  let L := univ.filter (fun u => G.degree u = 1)
  have hl : v ∈ L := mem_filter.mpr ⟨mem_univ _,(q.leaf_iff h hr).mpr he⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image L (transmission G) ⟨v,hl⟩
  have ha := (mem_filter.mp hi).2
  obtain ⟨j,hj,_⟩ := degree_eq_one_iff_existsUnique_adj.mp ha
  exact ⟨i,j,⟨ha,hj⟩,fun u hu => hmin u (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩

lemma star_range (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (ha : IsStar G) : ∀ i j, score T i - score T j ≤ (N-2)^2 := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨q⟩ := rooted h.connected r
  have hh (v : V) (hv : v ≠ r) : q.size T v = 1 :=
    (q.one_iff_leaf h ht hv).mpr (q.star_tips h hr hv)
  have hd : transmission G r = N-1 := by
    rw [← q.total_size h ht]
    calc
      _ = ∑ _v ∈ branches r, (1 : ℝ) :=
        sum_congr rfl fun v hv => hh v (mem_branches.mp hv)
      _ = _ := by simp [count_real]
  have hs (v : V) (hv : v ≠ r) : score T v - score T r = (N-2)^2 := by
    have he := q.trans_step h ht hv
    rw [q.center_step h.connected (hr v hv),hd,hh v hv] at he
    rw [leaf_formula h ht (show LeafEdge G v r from ⟨q.star_tips h hr hv,hr v hv⟩),
      q.star_distance h ht hr,show transmission G v = 2*N-3 by linarith only [he]]
    ring
  intro a b
  have hb (v : V) : 0 ≤ score T v-score T r ∧ score T v-score T r ≤ (N-2)^2 := by
    by_cases hv : v=r
    · simp [hv,sq_nonneg]
    rw [hs v hv]
    exact ⟨sq_nonneg _,le_rfl⟩
  linarith only [(hb a).2,(hb b).1]

lemma small_star (h : G.IsTree) (ht : Response (rates G) (fun _ => 1) T)
    (hm : ∀ v, transmission G r ≤ transmission G v) (hn : N < 4) : IsStar G := by
  obtain ⟨q⟩ := rooted h.connected r
  refine ⟨r,?_⟩
  intro v hv
  have hp : q.up v = r := by
    by_contra hne
    linarith only [hn,q.half_size h ht hm hne,q.one_size h ht v,
      q.size_child h ht (q.member_up hv)]
  rw [← hp]
  exact q.edge v hv

lemma sharp_line {n d w a : ℝ} (hn : 3 ≤ n)
    (he : a = 4*w - n*d - n*(n-1)) :
    (n-1) * (a - (n+(n-4)*w/(n-1))) =
      n * (3*w - n*(n-1) - (n-1)*d) := by
  rw [he]
  field_simp [show n-1 ≠ 0 by linarith]
  ring

lemma sharp_gap {n d w a : ℝ}
    (he : a = 4*w - n*d - n*(n-1)) :
    (n-1)*(a-(n-2)^2) =
    (n-4)*(w-(n-1)^2) + n*(3*w - n*(n-1) - (n-1)*d) := by
  rw [he]
  ring

theorem solution : TreeReleaseTarget := by
  refine ⟨pendant,?_⟩
  intro V _ _ _ G _ h hn n W
  have hx : 3 ≤ n := by unfold n; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n-1 := by linarith
  have hc := network h.connected
  have ht0 := response_exists hc (fun _ => 1)
  obtain ⟨T₀,ht₀⟩ := ht0.exists
  obtain ⟨r,_,hr⟩ := exists_min_image univ (transmission G) univ_nonempty
  have hm : ∀ v, transmission G r ≤ transmission G v := fun v => hr v (mem_univ _)
  obtain ⟨q⟩ := rooted h.connected r
  obtain ⟨hw,hstar⟩ := q.star_lower h ht₀ hx hm
  have hstar' (ha : IsStar G) : W = (n-1)^2 := by
    obtain ⟨u,hu⟩ := ha
    obtain ⟨p⟩ := rooted h.connected u
    exact p.star_distance h ht₀ hu
  refine ⟨hc,ht0,hw,⟨hstar,hstar'⟩,?_⟩
  intro T ht
  refine ⟨scale_wiener h ht,commute h ht,read_wiener h ht,fun _ _ => leaf_formula h ht,?_⟩
  obtain ⟨i,j,hl,hmin⟩ := least_leaf h ht hx
  obtain ⟨hd,he⟩ := q.leaf_bound h ht hm hmin
  have eqt : (n-1)*transmission G i = 3*W-n*(n-1) ↔ EqualArms G :=
    ⟨fun e => q.equal_of_tight h ht hx hm (he.mp e),q.tight_of_shape h ht hx hm hl.1⟩
  let a := score T i-score T j
  let z := n + (n-4)*W/(n-1)
  have ha : a = 4*W-n*transmission G i-n*(n-1) := leaf_formula h ht hl
  have hbest (u v) (hu : LeafEdge G u v) : score T u-score T v ≤ a := by
    rw [leaf_formula h ht hu,ha]
    linarith only [mul_le_mul_of_nonneg_left (hmin u hu.1) hn0.le]
  have h0 : 0 ≤ n*(3*W - n*(n-1) - (n-1)*transmission G i) :=
    mul_nonneg hn0.le (sub_nonneg.mpr hd)
  have hline : z ≤ a := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hn1
    rw [show (n-1)*(a-z) = _ from sharp_line hx ha]
    exact h0
  have hz : a = z ↔ EqualArms G := by
    rw [← eqt,← sub_eq_zero,← mul_eq_zero_iff_left hn1.ne',
      show (n-1)*(a-z) = _ from sharp_line hx ha,mul_eq_zero,
      or_iff_right hn0.ne',sub_eq_zero,eq_comm]
  have hg := sharp_gap ha
  have hbound : (n-2)^2 ≤ a := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hn1
    rw [hg]
    refine add_nonneg ?_ h0
    rcases le_or_gt 4 n with hn4|hn4
    · exact mul_nonneg (sub_nonneg.mpr hn4) (sub_nonneg.mpr hw)
    rw [hstar' (small_star h ht hm hn4), sub_self, mul_zero]
  refine ⟨⟨i,j,hl,hmin,hbest,hd,eqt,hline,hz,hbound⟩,?_,?_⟩
  · intro hn5
    refine ⟨fun hrange => ?_,star_range h ht⟩
    apply hstar
    apply le_antisymm _ hw
    have hx5 : 5 ≤ n := by unfold n; exact_mod_cast hn5
    have hu : a ≤ (n-2)^2 := hrange i j
    have hp := mul_nonpos_of_nonneg_of_nonpos hn1.le (sub_nonpos.mpr hu)
    rw [hg] at hp
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_right _ (show 0 < n-4 by linarith)
    linarith only [hp,h0]
  · intro β K hb hk hopt
    have hf := (uniform_criterion hc ht hb hk).mp hopt i j
    have hpos : 0 < (n-2)^2 := pow_pos (by linarith) _
    unfold a at hbound
    linarith only [hpos,hbound,hf]

end
end TreeRelease
