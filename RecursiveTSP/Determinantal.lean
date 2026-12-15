import RecursiveTSP.PairDet
import RecursiveTSP.BoundaryLaw

/-!
# Determinantal restriction to the surviving labels

The input consists of a diagonalized complement and its probability
generating identity at zero-one arguments. Extracting one-label marginals
and two-label cells needs no invertibility assumption.
-/

noncomputable section
namespace RecursiveTSP.Exterior
open Finset Matrix TSPGap

section General

variable {I : Type*} [DecidableEq I] [Fintype I] {F : Finset I}
    {w : Finset I → ℝ} {k : ℕ}

/-- Column associated to one boundary label, in the chosen eigenbasis. -/
def column (p : Fin k → ℝ) (v : I → ℝ) (V : Fin k → I → ℝ) (e : I) : Fin (k+1) → ℝ :=
  Fin.cons (v e) (fun i => Real.sqrt (p i) * V i e)

/-- Void probabilities of a determinantal law in coordinates of the
diagonalized complement. A forced eigenvector occupies the first row. -/
structure DiagonalLaw (w : Finset I → ℝ) (F : Finset I) where
  k : ℕ
  p : Fin k → ℝ
  v : I → ℝ
  V : Fin k → I → ℝ
  eig : ∀ l, 0 ≤ p l ∧ p l ≤ 1
  unit : energy F v = 1
  units : ∀ l, energy F (V l) = 1
  orthog : ∀ l, (∑ e ∈ F, v e * V l e) = 0
  frame : diagonal (Fin.cons 0 (fun l => 1 - p l)) +
    (∑ e ∈ F, vecMulVec (column p v V e) (column p v V e)) = 1
  void : ∀ A ⊆ F, weightMass w (fun T => T ∩ F ⊆ A) =
    (diagonal (Fin.cons 0 (fun l => 1 - p l)) +
      (∑ e ∈ A, vecMulVec (column p v V e) (column p v V e))).det

private theorem missing_label {e : I} (he : e ∈ F) (w : Finset I → ℝ) :
    weightMass w (fun T => e ∈ T) = weightMass w (fun T => T ∩ F ⊆ F) -
      weightMass w (fun T => T ∩ F ⊆ F.erase e) := by
  classical
  unfold weightMass
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun T _ => ?_
  rw [ite_eq_left inter_subset_right]
  by_cases h : e ∈ T
  · have hne : ¬ T ∩ F ⊆ F.erase e :=
      fun hh => notMem_erase e F (hh (mem_inter.mpr ⟨h,he⟩))
    rw [ite_eq_left h, ite_eq_right hne, sub_zero]
  · have hsub : T ∩ F ⊆ F.erase e := fun i hi => mem_erase.mpr
      ⟨fun he' => h (he' ▸ (mem_inter.mp hi).1), (mem_inter.mp hi).2⟩
    rw [ite_eq_right h, ite_eq_left hsub, sub_self]

private theorem pair_cells (w : Finset I → ℝ) (F : Finset I) {i j : I} (hij : i ≠ j) :
    weightMass w (fun T => T ∩ F = {i,j}) =
    weightMass w (fun T => T ∩ F ⊆ {i,j}) - weightMass w (fun T => T ∩ F ⊆ {i}) -
    weightMass w (fun T => T ∩ F ⊆ {j}) + weightMass w (fun T => T ∩ F ⊆ ∅) := by
  classical
  unfold weightMass
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  have hne : ({i,j} : Finset I) ≠ {i} := by
    intro he
    have := congrArg Finset.card he
    rw [card_pair hij,card_singleton] at this
    omega
  have hne' : ({i,j} : Finset I) ≠ {j} := by
    intro he
    have := congrArg Finset.card he
    rw [card_pair hij,card_singleton] at this
    omega
  by_cases h : T ∩ F ⊆ ({i,j} : Finset I)
  · by_cases hi : i ∈ T ∩ F
    · by_cases hj : j ∈ T ∩ F
      · have he : T ∩ F = {i,j} :=
          Subset.antisymm h (insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩)
        simp [he,hij,hne]
      · have he : T ∩ F = {i} := by
          ext e
          have hh : e ∈ T ∩ F → e = i ∨ e = j := fun he => by simpa using h he
          rw [mem_singleton]; grind
        simp [he,hij,Ne.symm hne]
    · by_cases hj : j ∈ T ∩ F
      · have he : T ∩ F = {j} := by
          ext e
          have hh : e ∈ T ∩ F → e = i ∨ e = j := fun he => by simpa using h he
          rw [mem_singleton]; grind
        simp [he,hij.symm,Ne.symm hne']
      · have he : T ∩ F = ∅ := by
          ext e
          have hh : e ∈ T ∩ F → e = i ∨ e = j := fun he => by simpa using h he
          grind
        simp [he, Ne.symm (insert_ne_empty i ({j} : Finset I))]
  · have hi : ¬T ∩ F ⊆ ({i} : Finset I) := fun hs => h (hs.trans (by simp))
    have hj : ¬T ∩ F ⊆ ({j} : Finset I) := fun hs => h (hs.trans (by simp))
    have h₀ : ¬T ∩ F ⊆ (∅ : Finset I) := fun hs => h (hs.trans (empty_subset _))
    have hne : T ∩ F ≠ ({i,j} : Finset I) := fun he => h he.subset
    rw [ite_eq_right h,ite_eq_right hi,ite_eq_right hj,ite_eq_right h₀,ite_eq_right hne]
    ring

namespace DiagonalLaw
variable (A : DiagonalLaw w F)

include A in
theorem marginal {e : I} (he : e ∈ F) :
    weightMass w (fun T => e ∈ T) = A.v e ^ 2 + ∑ l, A.p l * (A.V l e)^2 := by
  let u := column A.p A.v A.V e
  rw [missing_label he, A.void F (Subset.rfl),A.frame,det_one,A.void _ (erase_subset e F)]
  have hdiag : diagonal (Fin.cons 0 (fun l => 1 - A.p l)) +
      (∑ i ∈ F.erase e, vecMulVec (column A.p A.v A.V i) (column A.p A.v A.V i)) =
        diagonal (fun _ : Fin (A.k+1) => (1:ℝ)) + vecMulVec (-u) u := by
    have hf := A.frame
    rw [← sum_erase_add _ _ he, ← add_assoc] at hf
    rw [show diagonal (fun _ : Fin (A.k+1) => (1:ℝ)) = 1 by rfl, ← hf]
    have hn : vecMulVec (-u) u = -vecMulVec u u := by
      ext i j; simp [vecMulVec]
    rw [hn]
    exact (add_neg_cancel_right _ _).symm
  rw [hdiag,det_diag_rank_one]
  simp only [Pi.neg_apply,neg_mul,prod_const_one,mul_one,sum_neg_distrib,sub_add_cancel_left,
    neg_neg]
  rw [Fin.sum_univ_succ]
  simp only [u,column,Fin.cons_zero,Fin.cons_succ]
  simp_rw [← pow_two,mul_pow,Real.sq_sqrt (A.eig _).1]

theorem expected (S : Finset I) (hs : S ⊆ F) :
    expCard w S = energy S A.v + ∑ l, A.p l * energy S (A.V l) := by
  rw [expCard_eq_sum_marginal]
  rw [sum_congr rfl (fun e he => A.marginal (hs he)),sum_add_distrib]
  unfold energy
  rw [sum_comm (s := S) (t := univ)]
  simp_rw [mul_sum]

private theorem empty_det (d : Fin k → ℝ) :
    (diagonal (Fin.cons (0:ℝ) d)).det = 0 := by rw [det_diagonal, Fin.prod_univ_succ]; simp

private theorem singleton_det (d : Fin k → ℝ) (u : Fin (k+1) → ℝ) :
    (diagonal (Fin.cons (0:ℝ) d) + vecMulVec u u).det = (u 0)^2 * ∏ i, d i := by
  have h := det_pairMatrix d u 0
  simpa [pairMatrix] using h

theorem pair {i j : I} (hi : i ∈ F) (hj : j ∈ F) (hij : i ≠ j) :
    weightMass w (fun T => T ∩ F = {i,j}) =
      ∑ l, A.p l * zeroHits (univ.erase l) A.p *
        (A.v i * A.V l j - A.v j * A.V l i)^2 := by
  rw [pair_cells w F hij,A.void {i,j} (insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩),
    A.void {i} (singleton_subset_iff.mpr hi),
    A.void {j} (singleton_subset_iff.mpr hj), A.void _ (empty_subset F),sum_pair hij,sum_singleton,sum_singleton,
    sum_empty,add_zero,empty_det,singleton_det,singleton_det,← add_assoc]
  rw [show ∀ d u v, diagonal (Fin.cons (0:ℝ) d) + vecMulVec u u + vecMulVec v v =
    pairMatrix (k := A.k) d u v from fun _ _ _ => rfl,det_pairMatrix]
  rw [add_mul]
  have hh (l : Fin A.k) :
      (column A.p A.v A.V i 0 * column A.p A.v A.V j l.succ -
       column A.p A.v A.V j 0 * column A.p A.v A.V i l.succ)^2 =
      A.p l * (A.v i * A.V l j - A.v j * A.V l i)^2 := by
    simp only [column,Fin.cons_zero,Fin.cons_succ]
    rw [show A.v i * (Real.sqrt (A.p l)*A.V l j)-A.v j * (Real.sqrt (A.p l)*A.V l i) =
        Real.sqrt (A.p l) * (A.v i * A.V l j - A.v j * A.V l i) by ring,
      mul_pow,Real.sq_sqrt (A.eig l).1]
  simp_rw [hh]
  rw [show ∀ (x y z : ℝ), x+y+z-x-y+0 = z from fun _ _ _ => by ring]
  refine sum_congr rfl fun l _ => ?_
  unfold zeroHits
  ring

end DiagonalLaw
end General
section Bridge
variable {n : ℕ} {x y : Sym2 (Fin n) → ℝ} {μ : TreeDist n y}
  {r : Fin n} {W : Finset (Fin n)} {L R D : Labels n}
  {h : Geometry.ExteriorData x r W L R D}

private theorem boundary_event {G F E : Labels n} {i j : Sym2 (Fin n)}
    (hf : F ⊆ E) (hi : i ∈ F) (hj : j ∈ F) :
    G ∩ E = {i,j} ↔ G ∩ F = {i,j} ∧ (G ∩ (E \ F)).card = 0 := by
  rw [card_eq_zero]
  have hp : ({i,j} : Labels n) ⊆ F :=
    insert_subset_iff.mpr ⟨hi, singleton_subset_iff.mpr hj⟩
  constructor
  · intro h
    constructor
    · rw [← h]
      exact Subset.antisymm (inter_subset_inter (Subset.rfl) hf)
        (subset_inter inter_subset_left (h.symm ▸ hp))
    · refine eq_empty_of_forall_notMem fun e he => ?_
      obtain ⟨hg,hg'⟩ := mem_inter.mp he
      obtain ⟨he',hne⟩ := mem_sdiff.mp hg'
      exact hne (hp (h ▸ mem_inter.mpr ⟨hg,he'⟩))
  · rintro ⟨ha,hb⟩
    rw [← ha]
    refine Subset.antisymm ?_ (inter_subset_inter (Subset.rfl) hf)
    intro e he
    obtain ⟨hg,he'⟩ := mem_inter.mp he
    refine mem_inter.mpr ⟨hg,?_⟩
    by_contra hne
    exact notMem_empty e (hb ▸ mem_inter.mpr ⟨hg,mem_sdiff.mpr ⟨he',hne⟩⟩)

private theorem conditional_pair {F : Labels n} (hs : F ⊆ cutEdges W)
    (hp : 0 < connMass μ W)
    (hm : 0 < totalMass (avoidWeight (connLaw μ W) (cutEdges W \ F)))
    {i : ↥(L \ D)} {j : ↥(R \ D)} (hi : i.val ∈ F) (hj : j.val ∈ F) :
    h.test.cell μ i j =
      connMass μ W * totalMass (avoidWeight (connLaw μ W) (cutEdges W \ F)) *
      weightMass (avoidDist (connLaw μ W) (cutEdges W \ F))
        (fun G => G ∩ F = {i.val,j.val}) := by
  rw [mul_assoc,mul_comm (totalMass _),weightMass_avoidDist_mul hm]
  unfold connLaw
  rw [weightMass_faceDist, weightMass_face]
  unfold connMass at hp ⊢
  rw [mul_div_cancel₀ _ hp.ne']
  unfold PairTest.cell
  rw [TreeDist.probEvent_eq_sum]
  change weightMass μ.prob (h.test.eligible i j) = _
  apply weightMass_congr_of_support
  intro G hG
  have htr := μ.support_spanningTree G hG
  have hc := inducesTreeOn_iff_card htr W
  rw [InducesTreeOn, and_iff_right htr, inter_comm] at hc
  have hn : 1 ≤ W.card := card_pos.mpr h.nonempty
  change InducesTree W G ∧ G ∩ cutEdges W = {i.val,j.val} ↔ _
  rw [boundary_event hs hi hj, hc]
  have he : ((G ∩ internalEdges W).card + 1 = W.card) ↔
      ((G ∩ internalEdges W).card = W.card-1) := by omega
  rw [he,and_comm]

private theorem energy_original {L : Labels n} (S : Finset ↥L)
    (v : Sym2 (Fin n) → ℝ) :
    energy (original S) v = energy S (fun i => v i.val) :=
  sum_subtype_map_embedding (fun _ _ => rfl)

namespace Matched
variable (M : Matched μ h)

include M in
theorem avoiding_positive (hx : x ∈ subtourLP n) (S : Finset ↥(L \ D)) (T : Finset ↥(R \ D))
    (ht : 0 < target (demand x S T)) :
    0 < totalMass (avoidWeight (connLaw μ W) (omitLabels W S T)) := by
  have hd : 0 < demand x S T := by unfold target at ht; linarith
  have hn : totalMass (connLaw μ W) = 1 := (M.normalized hx).total
  rw [totalMass_avoidWeight]
  refine lt_of_lt_of_le ?_ (le_weightMass_avoid (M.normalized hx).nonneg _)
  linarith only [hd,hn,(M.before_delete hx S T).2.2]

/-- Pass from the determinantal void probabilities to the projection
representation of the actual joint cells of the original random tree. -/
def toProjectedLaw (M : Matched μ h) (hx : x ∈ subtourLP n)
    (S : Finset ↥(L \ D)) (T : Finset ↥(R \ D)) (ht : 0 < target (demand x S T))
    (A : DiagonalLaw (avoidDist (connLaw μ W) (omitLabels W S T))
      (original S ∪ original T)) : ProjectedLaw μ h S T := by
  have hs : original S ⊆ L := (original_sub S).trans sdiff_subset
  have ht' : original T ⊆ R := (original_sub T).trans sdiff_subset
  have hsep := h.disjoint.mono hs ht'
  have sub : original S ∪ original T ⊆ cutEdges W :=
    (union_subset_union hs ht').trans h.partition.subset
  have hsplit (f : Sym2 (Fin n) → ℝ) :
      (∑ e ∈ original S ∪ original T, f e) =
      (∑ i ∈ S, f i.val) + ∑ j ∈ T, f j.val := by
    rw [sum_union hsep]
    exact congrArg₂ (· + ·) (sum_subtype_map_embedding (fun _ _ => rfl))
      (sum_subtype_map_embedding (fun _ _ => rfl))
  refine ⟨A.k,A.p,fun i => A.v i.val,fun j => A.v j.val,
    fun l i => A.V l i.val,fun l j => A.V l j.val,A.eig,?_,?_,?_,?_,?_,?_⟩
  · exact (hsplit (fun e => (A.v e)^2)).symm.trans A.unit
  · intro l
    exact (hsplit (fun e => (A.V l e)^2)).symm.trans (A.units l)
  · intro l
    exact (hsplit (fun e => A.v e * A.V l e)).symm.trans (A.orthog l)
  · rw [A.expected _ subset_union_left]
    simp only [energy_original]
  · rw [A.expected _ subset_union_right]
    simp only [energy_original]
  · have hm := M.avoiding_positive hx S T ht
    have hcell (i : ↥(L \ D)) (hi : i ∈ S) (j : ↥(R \ D)) (hj : j ∈ T) :
        h.test.cell μ i j = connMass μ W * totalMass (avoidWeight (connLaw μ W)
          (omitLabels W S T)) * (∑ l, A.p l * zeroHits (univ.erase l) A.p *
            (A.v i.val * A.V l j.val - A.v j.val * A.V l i.val)^2) := by
      have hi' : i.val ∈ original S ∪ original T :=
        mem_union_left _ (mem_map.mpr ⟨i,hi,rfl⟩)
      have hj' : j.val ∈ original S ∪ original T :=
        mem_union_right _ (mem_map.mpr ⟨j,hj,rfl⟩)
      have hne : i.val ≠ j.val := fun he => disjoint_left.mp h.disjoint
        (mem_sdiff.mp i.property).1 (he.symm ▸ (mem_sdiff.mp j.property).1)
      rw [conditional_pair sub (M.positive hx) hm hi' hj', ← A.pair hi' hj' hne]
      rfl
    rw [sum_congr rfl (fun i hi => sum_congr rfl (hcell i hi))]
    simp_rw [← mul_sum]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]

/-- The combined exterior-pair theorem now only needs the diagonalized
determinantal law, with no assumptions on pair probabilities or side means. -/
theorem ofDeterminants (M : Matched μ h) (hx : x ∈ subtourLP n)
    (a : ∀ (S : Finset ↥(L \ D)) (T : Finset ↥(R \ D)), 0 < target (demand x S T) →
      Nonempty (DiagonalLaw (avoidDist (connLaw μ W) (omitLabels W S T))
        (original S ∪ original T))) : BoundaryLaw μ h where
  toMatched := M
  representation S T ht := (a S T ht).map (M.toProjectedLaw hx S T ht)

end Matched
end Bridge
end RecursiveTSP.Exterior
