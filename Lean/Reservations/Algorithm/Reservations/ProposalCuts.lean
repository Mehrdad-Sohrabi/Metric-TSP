import Reservations.AdmissibleInners
import Reservations.TreeExtra

/-!
# Acyclicity in Proposition ext:proposal, weighted cuts
For a directed cycle of length at least three the witness-membership
parts containing the cycle cells are disjoint. Each directed copy of
a link crossing one part may be charged to a witness cut in one of
two orientations. This suffices without charging the last root part.
-/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap Admissible
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 5200
variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : Fin n} {ι : Type*}

theorem no_mutual (hx : x ∈ subtourLP n) {D E I J : Finset (Fin n)}
    (hi : Side x D r I) (hj : Side x E r J) (hd : D ⊆ J) (he : E ⊆ I) : False := by
  have h := cut_ge hx (hi.ne.mono (subset_union_left (s₂:=J)))
    (show r ∉ I ∪ J from fun ha => (mem_union.mp ha).elim hi.root hj.root)
  have h₁ : pairSum x I (I ∪ J)ᶜ < 1 := lt_of_le_of_lt
    (pair_mono hx _ (compl_subset_compl.mpr (union_subset (hd.trans subset_union_right)
      subset_union_left))) hi.small
  have h₂ : pairSum x (J \ I) (I ∪ J)ᶜ < 1 := by
    refine lt_of_le_of_lt ?_ hj.small
    rw [pairSum_comm x (J \ I) _, pairSum_comm x J _]
    refine le_trans (pair_mono hx _ sdiff_subset) ?_
    rw [pairSum_comm x _ J,pairSum_comm x _ J]
    exact pair_mono hx _ (compl_subset_compl.mpr (union_subset (he.trans subset_union_left)
      subset_union_right))
  have e : I ∪ J = I ∪ (J \ I) := by ext; simp
  rw [cutSum_eq_pairSum,pairSum_comm] at h
  conv_rhs at h => arg 3; rw [e]
  rw [pairSum_union_right x _ disjoint_sdiff_self_right,pairSum_comm x _ I,
    pairSum_comm x _ (J \ I)] at h
  linarith only [h,h₁,h₂]

def arc (x : Sym2 (Fin n) → ℝ) (U V : Finset (Fin n)) (a b : Fin n) :=
  if a ∈ U ∧ b ∈ V then x s(a,b) else 0

theorem arc_nn (hx : x ∈ subtourLP n) (U V : Finset (Fin n)) (a b : Fin n) :
    0 ≤ arc x U V a b := by
  unfold arc
  split; exacts [hx.1 _,le_rfl]

theorem arc_sum (x : Sym2 (Fin n) → ℝ) (U V : Finset (Fin n)) :
    (∑ a, ∑ b, arc x U V a b) = pairSum x U V := by
  have h (a : Fin n) : (∑ b, arc x U V a b) =
      if a ∈ U then ∑ b ∈ V, x s(a,b) else 0 := by
    by_cases ha : a ∈ U
    · simp only [arc,ha,true_and,ite_true]
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp [arc,ha]
  simp_rw [h]
  rw [← sum_filter, filter_mem_eq_inter,univ_inter]
  rfl

theorem pair_sum_rows (x : Sym2 (Fin n) → ℝ) (B : Finset ι)
    (U V : ι → Finset (Fin n)) :
    (∑ i ∈ B, pairSum x (U i) (V i)) =
      ∑ a, ∑ b, ∑ i ∈ B, arc x (U i) (V i) a b := by
  simp_rw [← arc_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

theorem crossing_cap (hx : x ∈ subtourLP n) {B : Finset ι}
    (A I Y : ι → Finset (Fin n))
    (apart : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (A i) (A j))
    (covered : ∀ i ∈ B, ∀ u ∈ A i, ∀ v ∉ A i, ∃ j ∈ B,
      (u ∈ I j ∧ v ∈ Y j) ∨ (v ∈ I j ∧ u ∈ Y j)) :
    (∑ i ∈ B, cutSum x (A i)) ≤ 2 * ∑ j ∈ B, pairSum x (I j) (Y j) := by
  have rev : (∑ i ∈ B, pairSum x (Y i) (I i)) = ∑ i ∈ B, pairSum x (I i) (Y i) :=
    sum_congr rfl fun _ _ => pairSum_comm _ _ _
  simp_rw [cutSum_eq_pairSum]
  rw [two_mul,← rev] -- replace only one copy below
  conv_rhs => lhs; rw [rev]
  rw [pair_sum_rows x B A (fun i => (A i)ᶜ),pair_sum_rows x B I Y,pair_sum_rows x B Y I,
    ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have hi : 0 ≤ (∑ j ∈ B, arc x (I j) (Y j) a b) :=
    sum_nonneg fun j _ => arc_nn hx _ _ _ _
  have hy : 0 ≤ (∑ j ∈ B, arc x (Y j) (I j) a b) :=
    sum_nonneg fun j _ => arc_nn hx _ _ _ _
  by_cases h : ∃ i ∈ B, a ∈ A i ∧ b ∉ A i
  swap
  · have h0 : ∀ i ∈ B, arc x (A i) (A i)ᶜ a b = 0 := fun i hi =>
      ite_eq_right fun hm => h ⟨i,hi,hm.1,mem_compl.mp hm.2⟩
    rw [sum_eq_zero h0]
    exact add_nonneg hi hy
  obtain ⟨i,hB,ha,hb⟩ := h
  rw [sum_eq_single_of_mem i hB]
  swap
  · exact fun j hj hj' => ite_eq_right fun hm => disjoint_left.mp (apart j hj i hB hj') hm.1 ha
  rw [arc,ite_eq_left ⟨ha,mem_compl.mpr hb⟩]
  obtain ⟨j,hj,H|H⟩ := covered i hB a ha b hb
  · refine (le_trans ?_ (single_le_sum (s:=B) (f:=fun j => arc x (I j) (Y j) a b)
      (fun j _ => arc_nn hx _ _ _ _) hj)).trans (le_add_of_nonneg_right hy)
    rw [arc,ite_eq_left H]
  refine (le_trans ?_ (single_le_sum (s:=B) (f:=fun j => arc x (Y j) (I j) a b)
    (fun j _ => arc_nn hx _ _ _ _) hj)).trans (le_add_of_nonneg_left hi)
  rw [arc,ite_eq_left H.symm]

theorem no_partition (hx : x ∈ subtourLP n) {B : Finset ι} (ne : B.Nonempty)
    (A I Y : ι → Finset (Fin n))
    (ap : ∀ i ∈ B, (A i).Nonempty ∧ r ∉ A i)
    (bad : ∀ i ∈ B, pairSum x (I i) (Y i) < 1)
    (apart : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (A i) (A j))
    (covered : ∀ i ∈ B, ∀ u ∈ A i, ∀ v ∉ A i, ∃ j ∈ B,
      (u ∈ I j ∧ v ∈ Y j) ∨ (v ∈ I j ∧ u ∈ Y j)) : False := by
  have h₁ := crossing_cap hx A I Y apart covered
  have h₂ := sum_le_sum (s:=B) fun i hi => cut_ge hx (ap i hi).1 (ap i hi).2
  have h₃ := sum_lt_sum_of_nonempty ne bad
  simp only [sum_const,nsmul_eq_mul,mul_one] at h₂ h₃
  linarith only [h₁,h₂,h₃]

end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.no_partition
