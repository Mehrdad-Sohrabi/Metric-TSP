import Reservations.Counts
import Reservations.RegionPrices

/-!
# Negative association and factorial moments after a region becomes a tree

Given internal connectivity of P, fix one internal tree of positive
probability. Conditioning on all its labels being present gives the
same exterior distribution by the inside-outside independence theorem.
The resulting cylinder conditioning preserves negative association.
-/

noncomputable section
namespace Reservations.Exterior.Trees
open TSPGap Finset
open scoped Classical
variable {n : ℕ} {y : Vec n} {x : Vec (n+1)}
variable (μ : TreeDist n y) (P : Finset (Fin n))

/-- Direct conditioning of the finite tree law. -/
def onRegion (hp : 0 < μ.probEvent (InducesTreeOn P)) : Law (Sample n) where
  mass T := (asLaw μ).mass T * (if InducesTreeOn P T.val then (1:ℝ) else 0) /
    μ.probEvent (InducesTreeOn P)
  nonneg T := div_nonneg (mul_nonneg ((asLaw μ).nonneg _) (ite_nonneg zero_le_one le_rfl)) hp.le
  normalized := by
    rw [← sum_div]
    change (asLaw μ).avg (fun T => if InducesTreeOn P T.val then (1:ℝ) else 0) / _ = _
    rw [asLaw_event μ (InducesTreeOn P),div_self hp.ne']

theorem onRegion_event (hp : 0 < μ.probEvent (InducesTreeOn P))
    (A : Finset (Edge n) → Prop) [DecidablePred A] :
    (onRegion μ P hp).avg (fun T => if A T.val then (1:ℝ) else 0) =
      μ.probEvent (fun T => A T ∧ InducesTreeOn P T) / μ.probEvent (InducesTreeOn P) := by
  rw [← asLaw_event μ (fun T => A T ∧ InducesTreeOn P T),Law.avg,Law.avg,sum_div]
  apply sum_congr rfl
  intro T _
  by_cases ha : A T.val <;> simp [onRegion,ha]

namespace Conditioned

/-- Every label in K has an endpoint outside the region. -/
def ExteriorLabels (K : Finset (Edge n)) : Prop :=
  ∀ e ∈ K, ¬ ∀ v ∈ e, v ∈ P

omit μ in
theorem ExteriorLabels.outside {K : Finset (Edge n)} (hk : ExteriorLabels P K)
    {A : Finset (Edge n) → Prop} (hd : EventDependsOn A K) : OutsideDetermined P A := by
  intro S T eq
  apply hd
  ext e
  by_cases he : e ∈ K
  · have h : e ∈ outsidePart P S ↔ e ∈ outsidePart P T := by rw [eq]
    simpa only [mem_inter,he,mem_outsidePart,hk e he,not_false_eq_true,and_true] using h
  · simp [he]

omit μ in
theorem tree_cylinder {J : Finset (Edge n)} (hj : J ⊆ internalEdges P) :
    InsideDetermined P (cylinderEvent J ∅) := by
  have he (T : Finset (Edge n)) : cylinderEvent J ∅ T ↔ J ⊆ insidePart P T := by
    exact ⟨fun h e he => mem_insidePart.mpr ⟨h.1 he,(mem_internalEdges.mp (hj he)).2⟩,
      fun h => ⟨h.trans (insidePart_subset P T), by simp⟩⟩
  intro S T eq
  rw [he,he,eq]

theorem cylinder_exists (hP : P.Nonempty) (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    ∃ J ⊆ internalEdges P, 0 < μ.probEvent (cylinderEvent J ∅) ∧
      ∀ T, μ.prob T ≠ 0 → cylinderEvent J ∅ T → InducesTreeOn P T := by
  rw [probEvent_filter] at hp
  obtain ⟨T,hT,ht⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  have htr : InducesTreeOn P T := (mem_filter.mp hT).2
  let J := internalEdges P ∩ T
  refine ⟨J,inter_subset_left,?_,?_⟩
  · rw [probEvent_filter]
    have hm : cylinderEvent J ∅ T := ⟨inter_subset_right,by simp⟩
    exact lt_of_lt_of_le (lt_of_le_of_ne (μ.prob_nonneg T) ht.symm)
      (single_le_sum (fun S _ => μ.prob_nonneg S) (mem_filter.mpr ⟨mem_univ T, hm⟩))
  · intro S hs hc
    have hs' := μ.support_spanningTree S hs
    have hcard : J.card = P.card-1 := (tree_event_card hP htr.1).mp htr
    have hl := card_le_card (show J ⊆ internalEdges P ∩ S from subset_inter inter_subset_left hc.1)
    have hh := card_internal_inter_add_one_le hs' hP
    rw [tree_event_card hP hs']
    omega

theorem cylinder_scale (hμ : IsMaxEntropyLimit μ)
    (hp : 0 < μ.probEvent (InducesTreeOn P)) {J : Finset (Edge n)}
    (hj : J ⊆ internalEdges P)
    (hc : ∀ T, μ.prob T ≠ 0 → cylinderEvent J ∅ T → InducesTreeOn P T)
    (A : Finset (Edge n) → Prop) (ha : OutsideDetermined P A) [DecidablePred A] :
    μ.probEvent (fun T => cylinderEvent J ∅ T ∧ A T) =
      μ.probEvent (cylinderEvent J ∅) *
        (onRegion μ P hp).avg (fun T => if A T.val then (1:ℝ) else 0) := by
  have h1 : μ.probEvent (fun T => cylinderEvent J ∅ T ∧ A T ∧ InducesTreeOn P T) =
      μ.probEvent (fun T => cylinderEvent J ∅ T ∧ A T) := by
    rw [← weightMass_treeDist,← weightMass_treeDist]
    apply weightMass_congr_of_support
    exact fun T hn => ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,hc T hn h.1⟩⟩
  have h2 : μ.probEvent (fun T => cylinderEvent J ∅ T ∧ InducesTreeOn P T) =
      μ.probEvent (cylinderEvent J ∅) := by
    rw [← weightMass_treeDist,← weightMass_treeDist]
    apply weightMass_congr_of_support
    exact fun T hn => ⟨And.left,fun h => ⟨h,hc T hn h⟩⟩
  have h := hμ.condIndep P _ _ (tree_cylinder P hj) ha hp
  rw [h1,h2,← onRegion_event μ P hp A,div_mul_eq_mul_div] at h
  exact (div_left_inj₀ hp.ne').mp h

theorem negative (hμ : IsMaxEntropyLimit μ) (hP : P.Nonempty)
    (hp : 0 < μ.probEvent (InducesTreeOn P))
    {A B : Finset (Edge n) → Prop} [DecidablePred A] [DecidablePred B]
    {K L : Finset (Edge n)} (ha : Monotone A) (hb : Monotone B)
    (hda : EventDependsOn A K) (hdb : EventDependsOn B L)
    (hk : ExteriorLabels P K) (hl : ExteriorLabels P L) (hd : Disjoint K L) :
    (onRegion μ P hp).avg (fun T => if A T.val ∧ B T.val then (1:ℝ) else 0) ≤
      (onRegion μ P hp).avg (fun T => if A T.val then (1:ℝ) else 0) *
      (onRegion μ P hp).avg (fun T => if B T.val then (1:ℝ) else 0) := by
  obtain ⟨J,hj,hpos,hc⟩ := cylinder_exists μ P hP hp
  have ao := ExteriorLabels.outside P hk hda
  have bo := ExteriorLabels.outside P hl hdb
  have both : OutsideDetermined P (fun T => A T ∧ B T) :=
    fun S T eq => and_congr (ao S T eq) (bo S T eq)
  have h := hμ.negAssoc_cylinder ha hb hda hdb hd J ∅
  rw [cylinder_scale μ P hμ hp hj hc _ both, cylinder_scale μ P hμ hp hj hc _ ao,
    cylinder_scale μ P hμ hp hj hc _ bo] at h
  apply le_of_mul_le_mul_left _ (mul_pos hpos hpos)
  linarith only [h]

end Conditioned

namespace Conditioned
open Reservations.Exterior.Trees.Count

theorem exterior_layers (hμ : IsMaxEntropyLimit μ) (hP : P.Nonempty)
    (hp : 0 < μ.probEvent (InducesTreeOn P))
    (e : Edge n) (B : Finset (Edge n)) (he : e ∉ B)
    (he' : ¬ ∀ v ∈ e, v ∈ P) (hb : ExteriorLabels P B) (k : ℕ) :
    (onRegion μ P hp).avg (fun T => present e T * (if k < times B T then (1:ℝ) else 0)) ≤
      (onRegion μ P hp).avg (present e) *
      (onRegion μ P hp).avg (fun T => if k < times B T then (1:ℝ) else 0) := by
  let A := fun T : Finset (Edge n) => e ∈ T
  let H := fun T : Finset (Edge n) => k < (T ∩ B).card
  have hm : Monotone A := fun _ _ h => fun hi => h hi
  have hn : Monotone H := fun _ _ h => fun hi =>
    lt_of_lt_of_le hi (card_le_card (inter_subset_inter h Subset.rfl))
  have ha : EventDependsOn A {e} := by
    intro S T eq
    have hh := congrArg (fun W => e ∈ W) eq
    simpa only [A,mem_inter,mem_singleton, and_true,eq_iff_iff] using hh
  have hd : EventDependsOn H B := fun _ _ h => by simp only [H,h]
  have h := negative μ P hμ hP hp hm hn ha hd
    (fun j hj => by rw [mem_singleton] at hj; subst j; exact he') hb (disjoint_singleton_left.mpr he)
  have eq : (fun T => present e T * (if k < times B T then (1:ℝ) else 0)) =
      (fun T : Sample n => if A T.val ∧ H T.val then (1:ℝ) else 0) := by
    funext T
    by_cases ht : e ∈ T.val <;> simp [present,times,A,H,ht]
    by_cases hk : k < (T.val ∩ B).card <;> simp [hk]
  rw [eq]
  exact h

theorem exterior_mark (hμ : IsMaxEntropyLimit μ) (hP : P.Nonempty)
    (hp : 0 < μ.probEvent (InducesTreeOn P))
    (e : Edge n) (B : Finset (Edge n)) (he' : ¬ ∀ v ∈ e, v ∈ P)
    (hb : ExteriorLabels P B) (f : ℕ → ℝ) (hf : Monotone f) :
    (onRegion μ P hp).avg (fun T => present e T * f (times B T - 1)) ≤
      (onRegion μ P hp).avg (present e) * (onRegion μ P hp).avg (fun T => f (times B T)) := by
  have he := by_layers (onRegion μ P hp) (present e) (times (B.erase e)) B.card
    (fun T => card_le_card (inter_subset_right.trans (erase_subset e B)))
    (exterior_layers μ P hμ hP hp e _ (notMem_erase e B) he'
      (fun j hj => hb j (mem_erase.mp hj).2)) f hf
  refine le_trans ((onRegion μ P hp).avg_mono ?_) (he.trans ?_)
  · intro T
    by_cases ht : e ∈ T.val
    · simp only [present,ht,ite_true,one_mul]
      apply hf
      unfold times
      rw [inter_erase]
      by_cases hbe : e ∈ B
      · rw [card_erase_of_mem (mem_inter.mpr ⟨ht,hbe⟩)]
      · rw [erase_eq_of_notMem (by simp [hbe])]
        exact Nat.sub_le _ _
    · simp [present,ht]
  · refine mul_le_mul_of_nonneg_left ((onRegion μ P hp).avg_mono ?_) ?_
    · intro T
      exact hf (card_le_card (inter_subset_inter Subset.rfl (erase_subset e B)))
    · apply sum_nonneg
      intro T _
      exact mul_nonneg ((onRegion μ P hp).nonneg _) (ite_nonneg zero_le_one le_rfl)

theorem exterior_tree (hμ : IsMaxEntropyLimit μ) (hP : P.Nonempty)
    (hp : 0 < μ.probEvent (InducesTreeOn P))
    (A B : Finset (Edge n)) (ha : ExteriorLabels P A) (hb : ExteriorLabels P B) :
    Marked (onRegion μ P hp) (times A) (times B) := by
  intro f hf
  simp only [times_sum,sum_mul]
  rw [Law.avg_sum _ A (fun e T => present e T * f (times B T - 1)),
    Law.avg_sum _ A present,sum_mul]
  exact sum_le_sum fun e he => exterior_mark μ P hμ hP hp e B (ha e he) hb f hf

variable (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))

def draws (hp : 0 < ν.probEvent (InducesTreeOn P)) : Law (Triple n) :=
  joint (joint (onRegion ν P hp) (rootLaw hx)) (rootLaw hx)

theorem marked (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (hp : 0 < ν.probEvent (InducesTreeOn P))
    (D E : Finset (Edge (n+1))) (hd : ExteriorLabels P (lifted D))
    (he : ExteriorLabels P (lifted E)) :
    Marked (draws P hx ν hp) (total D) (total E) := by
  have h := marked_draw (rootLaw hx) (bit D) (bit E) (fun t => by unfold bit; split <;> decide)
  rw [total_eq D,total_eq E,draws]
  exact marked_joint (marked_joint (exterior_tree ν P hν hP hp _ _ hd he) h) h

omit μ in
theorem away_cut {D : Finset (Edge (n+1))} (hD : D ⊆ cutEdges (P.image Fin.castSucc)) :
    ExteriorLabels P (lifted D) := by
  intro e he hi
  have h := (map_cut_edge P e).mp (hD (mem_filter.mp he).2)
  obtain ⟨u,_,v,hv,rfl⟩ := mem_cutEdges_iff''.mp h
  exact mem_compl.mp hv (hi v (Sym2.mem_mk_right _ _))


theorem draws_avg (hp : 0 < ν.probEvent (InducesTreeOn P)) (f : Triple n → ℝ) :
    (draws P hx ν hp).avg f =
      splitMean hx (onRegion ν P hp) (fun T i j => f ((T,i),j)) := by
  rw [draws,joint_avg,joint_avg]
  rfl

theorem joint_count_avg (q : Law (Sample n)) (D : Finset (Edge (n+1))) :
    (joint (joint q (rootLaw hx)) (rootLaw hx)).avg (fun z => (total D z : ℝ)) =
      (∑ e ∈ lifted D, q.avg (present e)) +
      2 * (rootLaw hx).avg (fun i => (bit D i : ℝ)) := by
  rw [joint_avg,joint_avg]
  simp only [total,counts_eq,Nat.cast_add,Law.avg_add,Law.avg_const]
  rw [← q.avg_sum (lifted D) present]
  simp only [← times_sum]
  ring

theorem change_of_mean (hp : 0 < ν.probEvent (InducesTreeOn P))
    (D : Finset (Edge (n+1))) :
    (draws P hx ν hp).avg (fun z => (total D z : ℝ)) =
      lpCost (indicator D) x - ∑ e ∈ lifted D, (edgeMean ν e - conditionalEdge ν P e) := by
  have a (e : Edge n) : (asLaw ν).avg (present e) = edgeMean ν e :=
    asLaw_event ν (fun T => e ∈ T)
  have b (e : Edge n) : (onRegion ν P hp).avg (present e) = conditionalEdge ν P e :=
    onRegion_event ν P hp (fun T => e ∈ T)
  rw [← total_mean hx ν D,allDraws,draws,joint_count_avg,joint_count_avg,sum_sub_distrib]
  simp_rw [a,b]
  ring

theorem cut_total (hp : 0 < ν.probEvent (InducesTreeOn P)) :
    (draws P hx ν hp).avg (fun z => (total (cutEdges (P.image Fin.castSucc)) z : ℝ)) =
      exitMean x ν P := by
  have he : lifted (cutEdges (P.image Fin.castSucc)) = cutEdges P := by
    ext e
    simp [lifted,map_cut_edge]
  rw [change_of_mean,he,cut_lp,exitMean,excess]
  ring

theorem decrease (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (hp : 0 < ν.probEvent (InducesTreeOn P))
    {D : Finset (Edge (n+1))} (hd : D ⊆ cutEdges (P.image Fin.castSucc)) :
    (draws P hx ν hp).avg (fun z => (total D z : ℝ)) ≤ lpCost (indicator D) x := by
  rw [change_of_mean]
  apply sub_le_self
  refine sum_nonneg fun e he => sub_nonneg.mpr ?_
  exact (conditional_shift hx ν hν P hP hp).2.1 e
    (fun hi => away_cut P hd e he (mem_internalEdges.mp hi).2)
theorem cutoff21 (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (hp : 0 < ν.probEvent (InducesTreeOn P)) (he : excess x P < 2)
    {D : Finset (Edge (n+1))} (hd : D ⊆ cutEdges (P.image Fin.castSucc)) :
    exitMean x ν P * (draws P hx ν hp).avg (fun z =>
      if 21 < total (cutEdges (P.image Fin.castSucc)) z then (total D z : ℝ) else 0) ≤
      (draws P hx ν hp).avg (fun z => (total D z : ℝ)) / 1000000 := by
  let q := draws P hx ν hp
  let E := cutEdges (P.image Fin.castSucc)
  let m := q.avg (fun z => (total D z : ℝ))
  let p := exitMean x ν P
  have m0 : 0 ≤ m := sum_nonneg fun i _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _)
  have p0 : 0 ≤ p := by
    unfold p
    rw [← cut_total P hx ν hp]
    exact sum_nonneg fun i _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _)
  have p4 : p ≤ 4 := (attachment_interval hx ν hν P hP he).2.trans (by linarith)
  have he' := away_cut P (D := E) Subset.rfl
  have h := marked_factorial_avg (marked P hx ν hν hP hp D E (away_cut P hd) he')
    (marked P hx ν hν hP hp E E he' he') 21
  have hem : q.avg (fun z => (total E z : ℝ)) = p := cut_total P hx ν hp
  have hl : q.avg (fun z => if 21 < total E z then (total D z : ℝ) else 0) ≤
      m * p^21 / Nat.factorial 21 := by
    apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos 21 : (0:ℝ) < Nat.factorial 21)).mpr
    rw [← hem, ← Law.avg_mul_const]
    refine le_trans (q.avg_mono ?_) h
    intro z
    split
    · rename_i hk
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Nat.cast_le.mpr
      rw [← Nat.descFactorial_self 21]
      exact Nat.descFactorial_le 21 (by omega)
    · rw [zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left hl p0).trans ?_
  calc
    p * (m * p ^ 21 / Nat.factorial 21) = m * (p ^ 22 / Nat.factorial 21) := by ring
    _ ≤ m * ((4:ℝ)^22 / Nat.factorial 21) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ p0 p4 22) (Nat.cast_nonneg _)) m0
    _ ≤ m / 1000000 := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left Candidate.reserve.le m0

end Conditioned
end Reservations.Exterior.Trees
