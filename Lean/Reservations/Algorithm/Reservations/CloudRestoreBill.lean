import Reservations.CloudRestoreDiscount
import Reservations.SiteRootPayments
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The restoration bill with a fixed cap on each removed tail

The table's tail sum is indexed by distinct lifted cells. The active
grid supplies each such price at most once. The root term uses exact
inbound volume and only the root-free removed cells use a new cap. -/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n)
local notation "𝔼" => everyEdge d hx
local notation "σ" => sigmaPos C 𝔼 hc hK root (portionAt (T := T) C 𝔼 hc hK)
local notation "cap" => fun U => Option.getD (discounts C L root U)
    (restore (cutSum (splitPoint x root) U - 2))

def discountRefund (U : Piece n) := if root ∈ U then 0 else paidTail C L root U

theorem discount_restored_le :
    (∑ U ∈ univ.image (paperTail C (T := T)), σ U * (cap) U) ≤
      Grid.bill hc d.u (𝔼).removals (discountRefund C L root) := by
  let S := (univ.image (paperTail C (T := T))).filter fun U => 0 < σ U
  let A := Grid.active hc d.u (𝔼).removals
  let f := fun U => σ U * (cap) U
  have nn (U) : 0 ≤ (cap) U := by
    dsimp only
    cases h : discounts C L root U with
    | none => exact restore_nn _
    | some a => exact discounts_nn C L root U a h
  have nonneg (U) : 0 ≤ σ U := sigmaPos_nonneg C 𝔼 hc hK root _ _
  have hsub : S ⊆ A.image Family.lift := by
    intro U hU
    obtain ⟨V,hv,h,_,_⟩ := tail_active C 𝔼 hc hK root (mem_filter.mp hU).2
    exact mem_image.mpr ⟨V,hv,h⟩
  calc
    _ = ∑ U ∈ S, f U := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro U hU h
      have hn : ¬0 < σ U := fun h' => h (mem_filter.mpr ⟨hU,h'⟩)
      unfold f
      rw [le_antisymm (not_lt.mp hn) (nonneg U),zero_mul]
    _ ≤ ∑ U ∈ A.image Family.lift, f U :=
      sum_le_sum_of_subset_of_nonneg hsub fun U _ _ => mul_nonneg (nonneg U) (nn U)
    _ ≤ _ := by
      rw [sum_image lift_inj.injOn]
      refine sum_le_sum fun V hV => ?_
      unfold f
      by_cases hp : 0 < σ (Family.lift V)
      · obtain ⟨V',_,he,hr,hle⟩ := tail_active C 𝔼 hc hK root hp
        have he' := lift_inj he
        subst V'
        dsimp only
        rw [discounts_lift,cutSum_splitPoint_lift root _ hr,discountRefund,ite_eq_right hr]
        have same : cutSum x V - 2 = Grid.excess x V :=
          by rw [Grid.excess,ite_eq_right (Grid.member_info (mem_filter.mp hV).1).2]
        rw [same]
        exact mul_le_mul_of_nonneg_right hle (paidTail_nn C L root V)
      · rw [le_antisymm (not_lt.mp hp) (nonneg _),zero_mul]
        refine mul_nonneg (mem_filter.mp hV).2.2.le ?_
        unfold discountRefund
        split
        · exact le_rfl
        exact paidTail_nn C L root V

def paidField (U : Piece n) :=
  if root ∈ U then 2 * inbound C U - 4 else paidTail C L root U

def discountBill (U : Piece n) :=
  if U ∈ L.removals then paidField C L root U else rootOrRestore x root U

theorem discount_bill_sum :
    (∑ U ∈ members c, arrival hc d.u U * discountBill C L root U) =
    Grid.bill hc d.u L.removals (rootOrRestore x root) +
      ∑ U ∈ members c ∩ L.removals, arrival hc d.u U * paidField C L root U := by
  rw [← active_sum hc (shift_ok d) L.removals (discountBill C L root)]
  refine congrArg₂ (· + ·) (sum_congr rfl fun U hU => ?_) (sum_congr rfl fun U hU => ?_)
  · rw [discountBill,ite_eq_right (mem_filter.mp hU).2.1]
  rw [discountBill,ite_eq_left (mem_inter.mp hU).2]

theorem discount_clear :
    clearedTotal C 𝔼 hc hK (T := T) root +
      (∑ U ∈ univ.image (paperTail C (T := T)), σ U * (cap) U) ≤
    2 * chargeTotal hc d.u (roots c root) +
      (Grid.bill hc d.u L.removals (rootOrRestore x root) +
        ∑ U ∈ members c ∩ L.removals, arrival hc d.u U * paidField C L root U) := by
  have hs := active_sum hc (shift_ok d) (𝔼).removals (discountRefund C L root)
  have hr := discount_restored_le C L hc hK (T := T) root
  rw [empty_removals,inter_empty,sum_empty,add_zero] at hs
  rw [Grid.bill,empty_removals,hs] at hr
  rw [← discount_bill_sum,clearing_identity]
  refine (add_le_add le_rfl hr).trans (le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (root_fee_total (d := d) hc root) zero_le_two) le_rfl))
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun U hU => ?_
  rw [mul_left_comm (2:ℝ),← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (prices_nn hc (shift_ok d) hU).1
  have hne := (member_info hU).2
  have hi := inbound_cut C (hx := hx) (T := T) hc hK U
  unfold discountBill paidField rootOrRestore rootFee discountRefund
  by_cases hm : U ∈ L.removals
  · by_cases h : root ∈ U <;> simp [h,hm,hne]
    linarith
  rw [paidTail_keep C L root hm]
  by_cases h : root ∈ U <;> simp [h,hm,hne,Grid.excess]
  linarith only [hi]

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.discount_restored_le
#print axioms Reservations.Laminar.HeadSite.Access.discount_clear
