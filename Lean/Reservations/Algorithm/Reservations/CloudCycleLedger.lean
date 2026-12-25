import Reservations.CloudCycleShift
import Reservations.CloudCycleRates

/-!
# Paying the cycle and pendant losses on one comparison basis

The failed-edge assignment is kept at every claimant. On the cycle
interior the comparison basis may differ from the original one.
There the full failed-edge cap is available because interior vertices
are never claimants. The tests remain the same in both ledgers.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H T F : Labels q.final.card} {e : Label q.final.card} {U V : Piece n}

namespace HeavyDirections
variable {D : q.HeavyDirections J H T} {E : q.HeavyDirections J F T}

theorem Shift.full_cap (g : D.Shift E) (G : Edges n) (K : Finset (Piece n))
    (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ q.ordinary) :
    testMass x U (E.held U) + (q.loss U - E.charged U) ≤
    D.testCharge G U + 2*q.loss U + q.extra U - D.bypassShare G K U +
      (Column.f:ℝ)*(E.untested U).card := by
  have he : E.testCharge G U = D.testCharge G U := by
    simp only [testCharge,weight,blockedCount,testSlot,g.same]
  have hb : E.bypassShare G K U = D.bypassShare G K U := by
    simp only [bypassShare,g.same]
  rw [← he,← hb]
  unfold charged
  split
  next hs =>
    have ha := E.clear_charge G K hx hq hj hu hs
    unfold oneBill at ha
    linarith only [ha]
  linarith only [E.held_consumption (fun _ => ∅) (fun _ => ∅) G K hx hq hj hu,
    E.per_untested (fun _ => ∅) (fun _ => ∅) hx hq hj hu]

theorem Shift.clear_live_end (g : D.Shift E) {w r : ℝ} (hw : IncidenceRate w r)
    (C : q.CycleSet J) (hx : x ∈ subtourLP n) (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) (hu : U ∈ C.interior) :
    w*(q.loss U + ((C.contactEnds U).card:ℝ)*q.loss U) ≤ qE*q.loss U +
      (q.loss U - E.charged U) + r*((E.liveEnds C H U).card:ℝ) := by
  obtain ⟨hj',ho⟩ := mem_inter.mp (C.in_subset hu)
  have hn := q.loss_nn hx (q.ordinary_final ho)
  unfold charged
  split
  · have hb := (card_le_card (C.contactEnds_sub hj.1 U)).trans_eq
      (q.ordinary_degree (mem_filter.mp hj.1).1 hj' ho)
    have h₂ : w * (((C.contactEnds U).card:ℝ)*q.loss U) ≤ w * (2*q.loss U) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hn)
        hw.weight_nn
    linarith only [h₂,mul_le_mul_of_nonneg_right hw.free hn,
      mul_nonneg hw.rate_nn (Nat.cast_nonneg (α:=ℝ) (E.liveEnds C H U).card)]
  exact (g.charge_end hw C hx hj h t hk (C.in_subset hu)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card (g.live_sub hj h t hk hu))) hw.rate_nn))

theorem Shift.interior_charge (g : D.Shift E) {w r : ℝ} (hw : IncidenceRate w r)
    (C : q.CycleSet J) (hx : x ∈ subtourLP n) (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) (ht : 3 ≤ (q.terminals J).card) :
    w*(C.insideLoss + C.interiorFee) ≤ qE*C.insideLoss +
      (∑ U ∈ C.interior, (q.loss U - E.charged U)) +
      r*(2*((min (C.liveStrings H).card (q.largeStrings H J).card:ℕ):ℝ)) := by
  have bound (f : Piece n → ℝ) (m : ℕ)
      (localBound : ∀ U ∈ C.interior,
        w*(q.loss U + ((C.contactEnds U).card:ℝ)*q.loss U) ≤ qE*q.loss U +
          (q.loss U - E.charged U) + r*f U)
      (count : (∑ U ∈ C.interior, f U) ≤ 2*(m:ℝ)) :
      w*(C.insideLoss + C.interiorFee) ≤ qE*C.insideLoss +
        (∑ U ∈ C.interior, (q.loss U - E.charged U)) + r*(2*(m:ℝ)) := by
    have sums := sum_le_sum localBound
    simp only [sum_add_distrib,← mul_sum,C.interior_fee_sum] at sums
    unfold CycleSet.insideLoss
    linarith only [sums,mul_le_mul_of_nonneg_left count hw.rate_nn]
  rcases le_total (C.liveStrings H).card (q.largeStrings H J).card with hl|hl
  · rw [min_eq_left hl]
    exact bound (fun U => ((E.liveEnds C H U).card:ℝ)) _
      (fun _ hu => g.clear_live_end hw C hx hj h t hk hu)
      ((sum_le_sum_of_subset_of_nonneg C.in_subset (fun _ _ _ => Nat.cast_nonneg _)).trans
        (E.liveEnds_count C g.basis.sub hj H))
  rw [min_eq_right hl]
  exact bound (fun U => ((E.largeEnds H U).card:ℝ)) _
    (fun _ hu => g.charge_large_end hw C hx hj h t hk ht hu)
    ((sum_le_sum_of_subset_of_nonneg C.in_subset (fun _ _ _ => Nat.cast_nonneg _)).trans
      (E.largeEnds_count g.basis.sub hj H))

end HeavyDirections

namespace BranchBatch
variable (M : q.BranchBatch H T J)

def shiftedDue (U : Piece n) :=
  if U ∈ (q.circuit J).interior then ((M.fiber U).card:ℝ)*(Column.f:ℝ) else M.due U

theorem due_le_shifted (hx : x ∈ subtourLP n) (hq : q.Full) (U) :
    M.due U ≤ M.shiftedDue U := by
  unfold shiftedDue
  split
  · exact M.rough hx hq U
  exact le_rfl

theorem shifted_le_cap (hx : x ∈ subtourLP n) (hq : q.Full) (U) :
    M.shiftedDue U ≤ ((M.fiber U).card:ℝ)*(Column.f:ℝ) := by
  unfold shiftedDue
  split
  · exact le_rfl
  exact M.rough hx hq U

theorem shifted_claim (hu : U ∈ M.claimants) : M.shiftedDue U = M.due U := by
  have off : U ∉ (q.circuit J).interior :=
    fun mem => (q.circuit J).off_claimant hu (mem_inter.mp mem).1
  rw [shiftedDue,ite_eq_right off]

theorem shifted_total :
    (∑ U ∈ M.owners, M.shiftedDue U) =
      (∑ U ∈ (J ∩ q.ordinary) \ (q.circuit J).interior, M.due U) +
      (Column.f:ℝ)*(∑ U ∈ (q.circuit J).interior, ((M.fiber U).card:ℝ)) := by
  have total : (∑ U ∈ M.owners, M.shiftedDue U) =
      ∑ U ∈ J ∩ q.ordinary, M.shiftedDue U := by
    apply sum_subset M.sub
    intro U hu hn
    have he : M.fiber U = ∅ := not_nonempty_iff_eq_empty.mp fun h =>
      hn (mem_filter.mpr ⟨hu,h⟩)
    simp [shiftedDue,due,he]
  rw [total,← sum_sdiff (q.circuit J).in_subset,mul_sum]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun U hu => by rw [shiftedDue,ite_eq_right (mem_sdiff.mp hu).2]
  exact sum_congr rfl fun U hu => by rw [shiftedDue,ite_eq_left hu,mul_comm]

theorem outside_original (D : q.OrientedBlock J H T) (G : Edges n)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.dirs.Saturated) :
    (∑ e ∈ H, (1-q.cap e)) + M.outsideLoss ≤
      (D.bill G).shared + q.blockLosses J + q.overcharge J - (D.bill G).dPlus +
      q.hardLoss J + ∑ U ∈ M.owners, M.shiftedDue U := by
  have free : M.outsideLoss ≤ M.freeLoss :=
    sum_le_sum_of_subset_of_nonneg (show M.outsideFree ⊆ M.free from sdiff_subset)
      (fun _ hu _ => q.loss_nn hx (q.ordinary_final (mem_inter.mp (mem_sdiff.mp hu).1).2))
  exact (add_le_add le_rfl free).trans ((M.ledger D G hx hq hs).trans
    (add_le_add le_rfl (sum_le_sum fun U _ => M.due_le_shifted hx hq U)))

theorem outside_shifted (D : q.OrientedBlock J H T) (G : Edges n)
    {E : q.HeavyDirections J F T} (g : D.dirs.Shift E)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.dirs.Saturated) :
    (∑ e ∈ F, (1-q.cap e)) + M.outsideLoss +
      (∑ U ∈ (q.circuit J).interior, (q.loss U - E.charged U)) ≤
      (D.bill G).shared + q.blockLosses J + q.overcharge J - (D.bill G).dPlus +
      q.hardLoss J + ∑ U ∈ M.owners, M.shiftedDue U := by
  let C := q.circuit J
  let f (U) := D.dirs.testCharge G U + 2*q.loss U + q.extra U -
    D.dirs.bypassShare G D.bypass U
  have hs₁ : (∑ U ∈ ((J ∩ q.ordinary) \ C.interior),
      (testMass x U (D.dirs.tests U) + (∑ e ∈ M.fiber U, (1-q.cap e)) +
        (if U ∈ M.free then q.loss U else 0))) ≤
      ∑ U ∈ ((J ∩ q.ordinary) \ C.interior), (f U + M.due U) :=
    sum_le_sum fun _ hu => M.local_test D.dirs G D.bypass hx hq (mem_sdiff.mp hu).1
  have hs₂ : (∑ U ∈ C.interior, (testMass x U (E.held U) + (q.loss U - E.charged U))) ≤
      ∑ U ∈ C.interior, (f U + (Column.f:ℝ)*(E.untested U).card) :=
    sum_le_sum fun _ hu => g.full_cap G D.bypass hx hq M.path.rel.1 (C.in_subset hu)
  have eq : (((J ∩ q.ordinary) \ C.interior).filter (· ∈ M.free)) = M.outsideFree := by
    ext U
    simp only [mem_filter,mem_sdiff,outsideFree,free]
    tauto
  have hsum : (∑ U ∈ J ∩ q.ordinary, f U) =
      (D.bill G).shared + q.blockLosses J + q.overcharge J - (D.bill G).dPlus +
      q.hardLoss J := by
    rw [D.shared_total G hx M.path.rel.1,q.hard_eq M.path.rel,blockLosses,overcharge]
    simp only [f,OrientedBlock.bill,sum_add_distrib,sum_sub_distrib,← mul_sum]
    ring
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,eq,sum_add_distrib] at hs₁
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,M.cycle_count_eq C g hs] at hs₂
  have merge := (sum_sdiff C.in_subset (f:=f)).trans hsum
  have bill := M.outside_deficit C g hs
  rw [M.shifted_total,outsideLoss]
  unfold C at hs₁ hs₂ merge bill
  linarith only [hs₁,hs₂,merge,bill]

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.outside_shifted
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.Shift.interior_charge
