import Reservations.Mandatory

/-!
# Probability of a nonempty sublist

We realize the complementary variable used for negative association as
the count of labels away from the parent cut and away from its internal
tree. On the conditioning event that count and the cut count have a
constant sum.
-/
noncomputable section
namespace Reservations.Exterior.Single
open Finset TSPGap Real Trees Trials Exchange
open Reservations.Exterior.Trees.Count Trees.Conditioned
open scoped Classical
set_option maxHeartbeats 1500000
variable {Ω : Type} [Fintype Ω]

theorem mandatory_mean (q : Law Ω) (N X Y : Ω → ℕ)
    (hn : ∀ w, 0 < N w) (hs : ∀ w, X w + Y w = N w)
    (ht : IndependentSum q N) (hu : IndependentSum q X) (hm : Marked q Y Y)
    (ha : q.avg (fun w => (Y w:ℝ)*yes (N w)) ≤
      q.avg (fun w => (Y w:ℝ)) * q.avg (fun w => yes (N w)))
    {p : ℝ} (he : q.avg (fun w => (N w:ℝ)) = p) (hp : 2 ≤ p) (hp' : p ≤ 4) :
    0.978*q.avg (fun w => (X w:ℝ)) ≤ p*(1-q.avg (fun w => empty (X w))) := by
  let M := q.avg (fun w => (X w:ℝ))
  let y := q.avg (fun w => (Y w:ℝ))
  have hM : 0 ≤ M := sum_nonneg fun w _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _)
  have hy : 0 ≤ y := sum_nonneg fun w _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _)
  have hp0 : 0 ≤ p := by linarith
  have hpM : M + y = p := by
    unfold M y
    rw [← q.avg_add (fun w => (X w:ℝ)) (fun w => (Y w:ℝ))]
    simpa only [← Nat.cast_add,hs] using he
  by_cases h : y ≤ 0.36
  · have bound (w) : empty (X w) ≤ (Y w:ℝ)*yes (N w) + (Y w:ℝ)*((Y w-1:ℕ):ℝ)*(1/2) := by
      have hy1 : 0 ≤ (Y w:ℝ)*yes (N w) := mul_nonneg (Nat.cast_nonneg _) (by unfold yes; split <;> simp)
      have h2 : 0 ≤ (Y w:ℝ)*((Y w-1:ℕ):ℝ)*(1/2) := by positivity
      by_cases h0 : X w = 0
      · have h1 : N w = Y w := by simpa [h0] using (hs w).symm
        rw [empty,ite_eq_left h0,h1]
        by_cases hh : Y w = 1
        · norm_num [yes,hh]
        have h3 : 2 ≤ Y w := by have := hn w; omega
        have h4 : (2:ℝ) ≤ (Y w:ℝ) := by exact_mod_cast h3
        have h5 : (1:ℝ) ≤ ((Y w-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ Y w-1 by omega)
        rw [h1] at hy1
        linarith only [hy1,mul_le_mul h4 h5 (by norm_num) (Nat.cast_nonneg _)]
      · exact le_trans (by simp [empty,h0]) (add_nonneg hy1 h2)
    have hsum := q.avg_mono bound
    rw [q.avg_add (fun w => (Y w:ℝ)*yes (N w))
      (fun w => (Y w:ℝ)*((Y w-1:ℕ):ℝ)*(1/2)),
      q.avg_mul_const _ (fun w => (Y w:ℝ)*((Y w-1:ℕ):ℝ))] at hsum
    have h1 : q.avg (fun w => (Y w:ℝ)*yes (N w)) ≤ y*exp (1-p) :=
      ha.trans (mul_le_mul_of_nonneg_left ((one_cost q N ht hn).trans_eq (by rw [he])) hy)
    have h2 := hm (fun t => (t:ℝ)) (fun _ _ h => Nat.cast_le.mpr h)
    change q.avg _ ≤ y*y at h2
    have h3 : q.avg (fun w => empty (X w)) ≤ y*exp (1-p)+y*y/2 :=
      by linarith only [h1,h2,hsum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left h3 _) hp0)
    change 0.978*M ≤ _
    rw [show M = p-y by linarith]
    exact other_absent hy h hp hp'
  · have h1 := empty_cost q X hu
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left h1 _) hp0)
    change 0.978*M ≤ p*(1-exp (-M))
    by_cases hs : M ≤ 1.64
    · linarith only [small_absent hM hs,mul_le_mul_of_nonneg_right hp
        (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hM)))]
    exact large_absent (le_of_not_ge hs) (by linarith)

variable {n : ℕ} {x : Vec (n+1)} {P : Shore n}

theorem total_pos (hP : P.Nonempty) (z : Triple n) :
    0 < total (cutEdges (P.image Fin.castSucc)) z := by
  obtain ⟨a,ha⟩ := hP.image Fin.castSucc
  obtain ⟨W⟩ := (sampled_connected z.1.1 z.1.2 z.2).preconnected a (Fin.last n)
  obtain ⟨e,_,ha,hb⟩ := W.exists_boundary_dart (↑(P.image Fin.castSucc)) ha (last_not_mem P)
  unfold total count
  apply Multiset.card_pos.mpr
  intro hz
  have ht : s(e.fst,e.snd) ∈ (sampled z.1.1 z.1.2 z.2).filter
      (fun f => f ∈ cutEdges (P.image Fin.castSucc)) := Multiset.mem_filter.mpr
    ⟨e.adj.1,mem_cutEdges_pair.mpr (.inl ⟨ha,hb⟩)⟩
  simp [hz] at ht

def elsewhere (P : Shore n) := outsidePart P (univ : Finset (Edge n)) \ cutEdges P

theorem elsewhere_count (hP : P.Nonempty) {T : Sample n} (hT : InducesTreeOn P T.val) :
    times (cutEdges P) T + times (elsewhere P) T + (P.card-1) = n-1 := by
  have hf := (mem_treeFamily.mp T.property).1
  have hc := (tree_event_card hP (mem_treeFamily.mp T.property)).mp hT
  have h : T.val ∩ elsewhere P = (T.val \ internalEdges P) \ cutEdges P := by
    ext e
    by_cases he : e ∈ T.val
    · simp [elsewhere,mem_outsidePart,mem_internalEdges,he,hf e he]
    · simp [he]
  have eq : (T.val \ internalEdges P) ∩ cutEdges P = T.val ∩ cutEdges P := by
    ext e
    refine ⟨fun h => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp h).1).1,(mem_inter.mp h).2⟩,?_⟩
    intro h
    obtain ⟨ht,hh⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨ht,fun hi =>
      side_no_cross (P := P) (U := P) (.inl (Subset.refl P)) hi hh⟩,hh⟩
  unfold times
  rw [h,← eq,card_inter_add_card_sdiff,← hc,inter_comm (internalEdges P),add_comm,
    card_inter_add_card_sdiff]
  exact (mem_treeFamily.mp T.property).2.1


theorem anti_sole (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))
    (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    {D : Finset (Edge (n+1))} (hd : D ⊆ cutEdges (P.image Fin.castSucc)) :
    let q := draws P hx ν hp
    let N := total (cutEdges (P.image Fin.castSucc))
    q.avg (fun w => (total D w:ℝ)*yes (N w)) ≤
      q.avg (fun w => (total D w:ℝ)) * q.avg (fun w => yes (N w)) := by
  let C := cutEdges (P.image Fin.castSucc)
  let q := draws P hx ν hp
  let N := total C
  let Z := plus (plus (times (elsewhere P)) (bit Cᶜ)) (bit Cᶜ)
  have hb : ExteriorLabels P (elsewhere P) :=
    fun e he => (mem_outsidePart.mp (mem_sdiff.mp he).1).2
  have eq : lifted C = cutEdges P := by
    ext e
    simp only [lifted,C,mem_filter,mem_univ,true_and,map_cut_edge]
  have hdis : Disjoint (lifted D) (elsewhere P) := by
    refine disjoint_left.mpr fun e he he' => (mem_sdiff.mp he').2 ?_
    rw [← eq]
    exact mem_filter.mpr ⟨mem_univ _,hd (mem_filter.mp he).2⟩
  have h := anti_draw (rootLaw hx) (bit D) (bit Cᶜ) (fun i => by
    by_cases hi : i.val ∈ D
    · exact .inr (ite_eq_right (fun h => mem_compl.mp h (hd hi)))
    · exact .inl (ite_eq_right hi))
  have hh : Anti q (total D) Z := by
    rw [total_eq]
    exact anti_joint (anti_joint
      (anti_tree P ν hν hP hp _ _ (away_cut P hd) hb hdis) h) h
  let f := fun t : ℕ => if n-1+1 ≤ t+(P.card-1) then (1:ℝ) else 0
  have hf : Monotone f := by
    intro i j hij
    unfold f
    split <;> split <;> first | norm_num | omega
    all_goals omega
  have he (a : Triple n → ℝ) : q.avg (fun w => a w * yes (N w)) = q.avg (fun w => a w * f (Z w)) := by
    refine sum_congr rfl fun w _ => ?_
    by_cases ht : InducesTreeOn P w.1.1.val
    · have h1 : N w + Z w + (P.card-1) = n-1+2 := by
        have h2 := elsewhere_count hP ht
        have h3 (i : RootLabel n) : bit C i + bit Cᶜ i = 1 := by
          by_cases hi : i.val ∈ C <;> simp [Count.bit,hi]
        have h4 := h3 w.1.2
        have h5 := h3 w.2
        unfold N Z
        rw [total_eq,eq]
        unfold plus
        omega
      have ht' : 0 < N w := total_pos hP _
      have eq' : yes (N w) = f (Z w) := by
        unfold yes f
        split <;> split <;> first | rfl | omega
      simp only [eq']
    · have hz : q.mass w = 0 := by
        simp [q,draws,joint,onRegion,ht]
      rw [hz,zero_mul,zero_mul]
  have hh' := he (fun _ => 1)
  simp only [one_mul] at hh'
  change q.avg (fun w => (total D w:ℝ)*yes (N w)) ≤ _ * q.avg (fun w => yes (N w))
  rw [he,hh']
  exact hh f hf

theorem total_partition {C D : Finset (Edge (n+1))} (hd : D ⊆ C) (z : Triple n) :
    total D z + total (C \ D) z = total C z := by
  unfold total
  induction (sampled z.1.1 z.1.2 z.2) using Multiset.induction_on with
  | empty => simp [count]
  | cons e G ih =>
    simp only [count_cons_label]
    by_cases h : e ∈ D
    · simp [h,hd h]; omega
    · by_cases h' : e ∈ C <;> simp [h,h'] <;> omega

theorem sublist_exists (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))
    (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P < 2)
    {D : Finset (Edge (n+1))} (hd : D ⊆ cutEdges (P.image Fin.castSucc)) :
    let q := draws P hx ν hp
    0.978*q.avg (fun w => (total D w:ℝ)) ≤
      exitMean x ν P*(1-q.avg (fun w => empty (total D w))) := by
  let C := cutEdges (P.image Fin.castSucc)
  have h := RegionList.p_bounds hx ν hν hP he
  have hD := away_cut P (show C \ D ⊆ C from sdiff_subset)
  exact mandatory_mean _ (total C) _ (total (C \ D)) (total_pos hP) (total_partition hd)
    (sampled_bernoulli P hx ν hν hP hp _) (sampled_bernoulli P hx ν hν hP hp _)
    (marked P hx ν hν hP hp _ _ hD hD) (anti_sole hx ν hν hP hp sdiff_subset)
    (cut_total P hx ν hp) h.1 h.2

end Reservations.Exterior.Single
