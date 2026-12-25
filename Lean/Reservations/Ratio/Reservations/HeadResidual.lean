import Reservations.PricedPayment
import Reservations.ChildTolls

/-!
# The nonmixed head row after its exterior bill

With the nonmixed exterior score, the exterior debit of the head row is at most the draft's
nonmixed regional bill (`plain_debit`). By `paper_fits` that bill is paid by the exterior and toll
terms of the head allowance at remaining children, up to two explicit residuals: the regional
prices of regions whose own set is removed (`removedPhi`; in the draft these are part of the
site terms `V_i^h` of Proposition `head:sum`) and the small deductions `d⁺` (`smallPart`; in the
draft they are paid by the unused continuation inside Lemma `head:joint`).

`headBill_plain_le` states what is left of the head row: the table average and these residuals
against the joint and local terms of the head allowance and the separate allowances.
-/
noncomputable section
namespace Reservations.PricedHead
open Funded Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules
open _root_.Reservations.Directed
open Exterior.Exchange Exterior.Trees
set_option maxHeartbeats 2500000

variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (hc : IsMetric c) (L : D.Schedules hx) (tab : Retention.Table)

/-- The head allowance splits into its exterior and toll terms and its joint and local terms. -/
theorem head_split :
    bill hc D.u L.removals (fun U => Child.head (Child.coeff (Grid.excess x U)) (Grid.excess x U)) =
      bill hc D.u L.removals (fun U => Child.exterior (Grid.excess x U) +
        Child.tollTerm (Grid.excess x U)) +
      bill hc D.u L.removals (fun U => Child.joint (Grid.excess x U) +
        (gamma:ℝ)*Child.localTerm (Child.coeff (Grid.excess x U)) (Grid.excess x U)) := by
  unfold bill Child.head
  rw [← sum_add_distrib]
  exact sum_congr rfl fun U _ => by ring

/-- **The nonmixed head row after its exterior bill.** With the nonmixed score, the head row is at
most the table average plus the two residuals of `paper_fits`, minus the joint and local terms of
the head allowance and the separate allowances. -/
theorem headBill_plain_le :
    headBillAt hc L tab L.plainScore ≤
      (gamma:ℝ)*(tab.average) +
      (cQ:ℝ)*∑ R : D.Region, L.removedPhi R +
      (cQ:ℝ)*∑ R : D.Region, R.price*L.smallPart R -
      ((mu:ℝ)*gamma*(L.exterior) + 2*(gamma:ℝ)*chargeTotal hc D.u (roots c (Fin.last n)) +
        (poleCost:ℝ)*(3/2-tourOpt c+precision) +
        (Ggap:ℝ)*skippedExcess hc x D.u +
        bill hc D.u L.removals (fun U => Child.joint (Grid.excess x U) +
          (gamma:ℝ)*Child.localTerm (Child.coeff (Grid.excess x U)) (Grid.excess x U))) := by
  have h1 := L.plain_debit hc
  have h2 := L.paper_fits hc
  have h3 := head_split hc L
  unfold headBillAt
  rw [h3]
  linarith only [h1,h2]

section Payment
variable {T K₀ : Finset (Label (n+1))} (links : CommonLinks L K₀) (W : Realized L T)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ)

/-- The priced bill with the nonmixed head row in its residual form (`headBill_plain_le`). -/
def residualBill :=
  (cQ:ℝ)*L.tauBill +
    ((gamma:ℝ)*(tab.average) + (cQ:ℝ)*∑ R : D.Region, L.removedPhi R +
      (cQ:ℝ)*∑ R : D.Region, R.price*L.smallPart R -
      ((mu:ℝ)*gamma*(L.exterior) + 2*(gamma:ℝ)*chargeTotal hc D.u (roots c (Fin.last n)) +
        (poleCost:ℝ)*(3/2-tourOpt c+precision) + (Ggap:ℝ)*skippedExcess hc x D.u +
        bill hc D.u L.removals (fun U => Child.joint (Grid.excess x U) +
          (gamma:ℝ)*Child.localTerm (Child.coeff (Grid.excess x U)) (Grid.excess x U)))) -
    atSites L (allowance L) - supply L (Fin.last n) credit - pathRoom hc links W credit -
    childRoom hc L

/-- With the nonmixed score the priced bill is at most its residual form, with no hypothesis. -/
theorem bill_plain_le_residual :
    attachmentBillAt hc links W credit tab L.plainScore ≤ residualBill hc L tab links W credit := by
  have h := headBill_plain_le hc L tab
  unfold attachmentBillAt residualBill
  linarith only [h]

/-- **The nonmixed payment target in residual form.** Paying the residual bill (for instance at
the optimal offers) pays the priced bill with the nonmixed score; together with `assemble_plain`
this is the nonmixed route. -/
theorem paid_plain_of_residual {amount : ℝ} (h : residualBill hc L tab links W credit ≤ amount) :
    attachmentBillAt hc links W credit tab L.plainScore ≤ amount :=
  (bill_plain_le_residual hc L tab links W credit).trans h

end Payment

end Reservations.PricedHead
