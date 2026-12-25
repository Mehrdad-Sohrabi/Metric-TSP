import Reservations.SiteRootVolume
import Reservations.SiteHeadShift
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The exact charged quantity at removed root members
Four units of root allowance are taken at the member's arrival
price. The remaining directional volume is kept explicit here and
cancelled against the opposite cleared orientations in the site sum.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1
set_option maxHeartbeats 4100000
set_option maxRecDepth 5300
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n)
local notation "𝔼" => everyEdge d hx
local notation "W" => siteWeights C L hc hK (T := T) root
local notation "σ" => sigmaPos C 𝔼 hc hK root (portionAt (T := T) C 𝔼 hc hK)

def rootSpending (U : Piece n) :=
  if root ∈ U then 2 * inbound C U - 4 else restore (Grid.excess x U)

theorem root_fee_total :
    (∑ U ∈ members c, arrival hc d.u U * rootFee root U) ≤ chargeTotal hc d.u (roots c root) := by
  unfold roots
  rw [cell_sum hc d.u (rootFee root) (by simp [rootFee])]
  refine sum_le_sum fun U hU => mul_le_mul_of_nonneg_right ?_ ?_
  · change arrival hc d.u U ≤ lifetime hc d.u U
    rw [← life_price hc (shift_ok d) hU]
    exact le_add_of_nonneg_right (prices_nn hc (shift_ok d) hU).2.2.1
  · unfold rootFee
    split <;> norm_num

def cutBill (U : Piece n) :=
  if U ∈ L.removals then rootSpending C root U else rootOrRestore x root U

theorem cut_bill_sum :
    (∑ U ∈ members c, arrival hc d.u U * cutBill C L root U) =
    Grid.bill hc d.u L.removals (rootOrRestore x root) +
      ∑ U ∈ members c ∩ L.removals, arrival hc d.u U * rootSpending C root U := by
  rw [← active_sum hc (shift_ok d) L.removals (cutBill C L root)]
  refine congrArg₂ (· + ·) (sum_congr rfl fun U hU => ?_) (sum_congr rfl fun U hU => ?_)
  · rw [cutBill,ite_eq_right (mem_filter.mp hU).2.1]
  rw [cutBill,ite_eq_left (mem_inter.mp hU).2]

theorem root_clear :
    clearedTotal C 𝔼 hc hK (T := T) root +
      (∑ U ∈ univ.image (paperTail C (T := T)),
        σ U * restore (cutSum (splitPoint x root) U - 2)) ≤
    2 * chargeTotal hc d.u (roots c root) +
      (Grid.bill hc d.u L.removals (rootOrRestore x root) +
        ∑ U ∈ members c ∩ L.removals, arrival hc d.u U * rootSpending C root U) := by
  have hs := active_sum hc (shift_ok d) (𝔼).removals (refund x root)
  have hr := restored_le C 𝔼 hc hK (T := T) root
  rw [empty_removals,inter_empty,sum_empty,add_zero] at hs
  rw [Grid.bill,empty_removals,hs] at hr
  rw [← cut_bill_sum,clearing_identity]
  refine (add_le_add le_rfl hr).trans (le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (root_fee_total (d := d) hc root) zero_le_two) le_rfl))
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun U hU => ?_
  rw [mul_left_comm (2:ℝ),← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (prices_nn hc (shift_ok d) hU).1
  have hne := (member_info hU).2
  have hi := inbound_cut C (hx := hx) (T := T) hc hK U
  unfold cutBill rootSpending rootOrRestore rootFee HeadT1.refund
  by_cases h : root ∈ U <;> by_cases hm : U ∈ L.removals <;>
    simp [h,hm,hne,Grid.excess] <;> linarith only [hi]

def rootOpening (U : Piece n) :=
  arrival hc d.u U * (rootSpending C root U - (inbound C U + outbound C L U))

def rootNeed : ℝ :=
  2 * chargeTotal hc d.u (roots c root) + reachedLoss hn C 𝔼 hc hK (T := T) W root +
    Grid.bill hc d.u L.removals (rootOrRestore x root) +
    ∑ U ∈ members c ∩ L.removals, rootOpening C L hc root U

theorem root_bound (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) :
    SiteNeedBound hn C L hc hK hn2 hT root (rootNeed hn C L hc hK (T := T) root) := by
  obtain ⟨g,hg,hdom,h⟩ := site_reached hn C L hc hK hn2 hT root W
  refine ⟨g,hg,hdom,h.trans ?_⟩
  rw [attachment_members,rootNeed]
  simp only [rootOpening,mul_sub,sum_sub_distrib]
  linarith only [root_clear C L hc hK (T := T) root]

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.root_bound
