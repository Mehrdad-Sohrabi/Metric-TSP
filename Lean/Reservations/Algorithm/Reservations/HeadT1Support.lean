import Reservations.HeadT1Mean
import Reservations.HeadClear
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Restoration prices on the remaining children, §8

A direction witnessing a positive tail price is paid. Its two sides are
remaining children and neither contains the root. This permits a single
charge for all the directions sharing the same tail.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 3500000

theorem restore_nn (e : ℝ) : 0 ≤ restore e := by
  have hb : 0 ≤ restoreBound e := by
    unfold restoreBound
    split_ifs with h
    · rcases le_total 0 (2-e) with h' | h'
      · rw [max_eq_right h']
        linarith only [h]
      · rw [max_eq_left h']
        linarith only [h]
    exact le_max_left _ _
  unfold restore
  split
  · refine le_min hb (div_nonneg ?_ denominator.le)
    unfold area
    split
    · positivity
    · linarith
  exact hb

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n)

local notation "σ" => sigmaPos C L hc hK root (portionAt (T := T) C L hc hK)

/-- A positive tail price is attained on a root-free remaining child. -/
theorem tail_active {U : Finset (Cities n)} (hp : 0 < σ U) :
    ∃ V ∈ active hc d.u L.removals, Family.lift V = U ∧ root ∉ V ∧
      σ U ≤ arrival hc d.u V := by
  have hs : σ U ≤ σ U := le_rfl
  unfold sigmaPos at hs
  rcases (Finset.le_fold_max (σ U)).mp hs with h | ⟨⟨i,b⟩,hi,hprice⟩
  · exact (hp.not_ge h).elim
  obtain ⟨_,ht,h₁,h₂,e,he⟩ := mem_filter.mp hi
  simp only [paperTail] at ht
  change root ∉ paperSide C i false at h₁
  change root ∉ paperSide C i true at h₂
  change 0 < portionAt (T := T) C L hc hK i e at he
  change σ U ≤ ((C.fullPrescription T).links L hc hK).s i at hprice
  induction i using Fin.addCases with
  | right k =>
    rw [full_s_free C L hc hK (T := T) k] at hprice
    exact (hp.not_ge hprice).elim
  | left j =>
    let V := paperSide C (T := T) (Fin.castAdd _ j) (!b)
    have hr : root ∉ V := by cases b <;> assumption
    have hm : V ∈ (adjOf C j).parent.children ∧ V ∈ (adjOf C j).endpoints := by
      unfold V paperSide
      rw [Fin.addCases_left]
      change sideOf (adjOf C j) (!b) ∈ _ ∧ sideOf (adjOf C j) (!b) ∈ _
      cases b
      · exact ⟨(adjOf C j).right,mem_insert_of_mem (mem_singleton_self _)⟩
      · exact ⟨(adjOf C j).left,mem_insert_self _ _⟩
    obtain ⟨hmV,ha⟩ := Grid.child_info hc _ hm.1
    have hn : V ∉ L.removals := disjoint_left.mp (paid_accept C L hc hK j he) hm.2
    have hp' : σ U ≤ arrival hc d.u V := hprice.trans_eq ((paid_price C L hc hK (T := T) j).trans ha.symm)
    exact ⟨V,mem_filter.mpr ⟨hmV,hn,hp.trans_le hp'⟩,ht,hr,hp'⟩

/-- Restoration amount per remaining child, including the root exclusion. -/
def refund (x : Vec n) (r : Fin n) (V : Finset (Fin n)) : ℝ :=
  if r ∈ V then 0 else restore (Grid.excess x V)

theorem lift_inj : Function.Injective (Family.lift : Finset (Fin n) → Finset (Fin (n+1))) := by
  intro s t h
  unfold Family.lift at h
  exact Finset.map_injective _ h

/-- The actual sum over all split tails, with multiplicities removed. -/
theorem restored_le :
    (∑ U ∈ univ.image (paperTail C (T := T)),
      σ U * restore (cutSum (splitPoint x root) U - 2)) ≤
      Grid.bill hc d.u L.removals (refund x root) := by
  let S := (univ.image (paperTail C (T := T))).filter fun U => 0 < σ U
  let A := active hc d.u L.removals
  let f := fun U => σ U * restore (cutSum (splitPoint x root) U - 2)
  have hsub : S ⊆ A.image Family.lift := by
    intro U hU
    obtain ⟨V,hv,h,_,_⟩ := tail_active C L hc hK root (mem_filter.mp hU).2
    exact mem_image.mpr ⟨V,hv,h⟩
  calc
    _ = ∑ U ∈ S, f U := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro U hU h
      have hn : ¬0 < σ U := fun h' => h (mem_filter.mpr ⟨hU,h'⟩)
      unfold f
      rw [le_antisymm (not_lt.mp hn) (sigmaPos_nonneg C L hc hK root _ _),zero_mul]
    _ ≤ ∑ U ∈ A.image Family.lift, f U := by
      exact sum_le_sum_of_subset_of_nonneg hsub (fun U _ _ =>
        mul_nonneg (sigmaPos_nonneg C L hc hK root _ U) (restore_nn _))
    _ ≤ _ := by
      rw [sum_image lift_inj.injOn]
      refine sum_le_sum fun V hV => ?_
      unfold f
      by_cases hp : 0 < σ (Family.lift V)
      · obtain ⟨V',_,he,hr,hle⟩ := tail_active C L hc hK root hp
        obtain rfl := lift_inj he
        rw [cutSum_splitPoint_lift root _ hr,refund,ite_eq_right hr,Grid.excess,
          ite_eq_right (Grid.member_info (mem_filter.mp hV).1).2]
        exact mul_le_mul_of_nonneg_right hle (restore_nn _)
      · rw [le_antisymm (not_lt.mp hp) (sigmaPos_nonneg C L hc hK root _ _),zero_mul]
        refine mul_nonneg (mem_filter.mp hV).2.2.le ?_
        unfold refund
        split
        · exact le_rfl
        exact restore_nn _

end Reservations.Laminar.HeadT1
