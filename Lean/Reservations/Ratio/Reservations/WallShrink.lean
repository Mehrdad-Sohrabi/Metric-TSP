import Reservations.AdmissibleInners

/-! §8. Reducing a feasible vector successively in each coordinate
leaves every positive coordinate covered by a tight constraint. This
finite construction will be used twice at a rule (i) wall. -/
noncomputable section
namespace Reservations.WallCharge
open Finset TSPGap Admissible
open scoped Classical
set_option maxHeartbeats 1400000
variable {n : ℕ} {ι α : Type} [Fintype ι] (p : ι → Fin n)

def weight (v : ι → ℝ) (I : Finset (Fin n)) : ℝ :=
  ∑ j ∈ univ.filter (fun j => p j ∈ I), v j

theorem weight_sub (m v : ι → ℝ) (I : Finset (Fin n)) :
    weight p (m - v) I = weight p m I - weight p v I := by
  simp only [weight,Pi.sub_apply,sum_sub_distrib]

theorem weight_add (v : ι → ℝ) {I J : Finset (Fin n)} (off : Disjoint I J) :
    weight p v (I ∪ J) = weight p v I + weight p v J := by
  have h : univ.filter (fun j => p j ∈ I ∪ J) =
      univ.filter (fun j => p j ∈ I) ∪ univ.filter (fun j => p j ∈ J) := by
    ext j
    simp
  have sep : Disjoint (univ.filter (fun j => p j ∈ I)) (univ.filter (fun j => p j ∈ J)) :=
    disjoint_left.mpr fun _ hi hj => disjoint_left.mp off
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  unfold weight
  rw [h,sum_union sep]

theorem weight_total (v : ι → ℝ) {I : Finset (Fin n)}
    (cover : ∀ j, v j ≠ 0 → p j ∈ I) : weight p v I = ∑ j, v j := by
  apply sum_subset (filter_subset _ _)
  intro j hj h
  by_contra ne
  exact h (mem_filter.mpr ⟨hj,cover j ne⟩)

/-- The sets of the constraints need not be distinct or nested. -/
theorem shrink (F : Finset α) (A : α → Finset (Fin n)) (d : α → ℝ)
    (m : ι → ℝ) (nn : 0 ≤ m) (fits : ∀ I ∈ F, d I ≤ weight p m (A I)) :
    ∃ v : ι → ℝ, 0 ≤ v ∧ v ≤ m ∧ (∀ I ∈ F, d I ≤ weight p v (A I)) ∧
      ∀ j, v j ≠ 0 → ∃ I ∈ F, p j ∈ A I ∧ d I = weight p v (A I) := by
  suffices h : ∀ S : Finset ι, ∃ v : ι → ℝ, 0 ≤ v ∧ v ≤ m ∧
      (∀ I ∈ F, d I ≤ weight p v (A I)) ∧
      ∀ j ∈ S, v j ≠ 0 → ∃ I ∈ F, p j ∈ A I ∧ d I = weight p v (A I) by
    obtain ⟨v,a,b,c,hv⟩ := h univ
    exact ⟨v,a,b,c,fun j => hv j (mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨m,nn,le_rfl,fits,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨v,vnn,vm,ok,tight⟩ := ih
    let G := F.filter fun I => p i ∈ A I
    let slack := fun I => weight p v (A I) - d I
    let H := insert (v i) (G.image slack)
    have vi : v i ∈ H := mem_insert_self _ _
    let r := H.min' ⟨_,vi⟩
    have hr : r ∈ H := min'_mem _ _
    have small : ∀ t ∈ H, r ≤ t := fun t ht => min'_le _ _ ht
    have nnr : 0 ≤ r := by
      rcases mem_insert.mp hr with eq|h
      · exact eq.symm ▸ vnn i
      obtain ⟨I,hI,e⟩ := mem_image.mp h
      exact e ▸ sub_nonneg.mpr (ok I (mem_filter.mp hI).1)
    let w := fun j => v j - if i = j then r else 0
    have nonneg : 0 ≤ w := by
      intro j
      by_cases he : i = j
      · subst j
        simpa [w] using sub_nonneg.mpr (small _ vi)
      simpa [w,he] using vnn j
    have lo : w ≤ v := by
      intro j
      change v j - (if i = j then r else 0) ≤ v j
      exact sub_le_self _ (by split <;> first | exact nnr | exact le_rfl)
    have diff (I : α) : weight p w (A I) =
        weight p v (A I) - if p i ∈ A I then r else 0 := by
      simp only [weight,w,sum_sub_distrib,sum_ite_eq,mem_filter,mem_univ,true_and]
    have fit : ∀ I ∈ F, d I ≤ weight p w (A I) := by
      intro I hI
      rw [diff]
      split
      · rename_i hit
        have t : slack I ∈ H := mem_insert_of_mem (mem_image_of_mem slack
          (show I ∈ G from mem_filter.mpr ⟨hI,hit⟩))
        exact le_sub_comm.mp (small _ t)
      simpa only [sub_zero] using ok I hI
    refine ⟨w,nonneg,lo.trans vm,fit,?_⟩
    intro j hj pos
    rcases mem_insert.mp hj with hji|hs
    · subst j
      have rm : r ≠ v i := by
        intro e
        exact pos (by simp [w,e])
      obtain ⟨I,hI,e⟩ := mem_image.mp ((mem_insert.mp hr).resolve_left rm)
      obtain ⟨hF,hit⟩ := mem_filter.mp hI
      refine ⟨I,hF,hit,?_⟩
      rw [diff,if_pos hit,← e]
      exact (sub_sub_cancel _ _).symm
    have ne : v j ≠ 0 := fun z => pos (le_antisymm ((lo j).trans z.le) (nonneg j))
    obtain ⟨I,hI,hi,eq⟩ := tight j hs ne
    refine ⟨I,hI,hi,le_antisymm (fit I hI) ?_⟩
    rw [eq]
    exact sum_le_sum (fun k _ => lo k)

end Reservations.WallCharge
#print axioms Reservations.WallCharge.shrink
