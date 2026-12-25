import Reservations.PaymentSplit
import Reservations.HeadResidual

/-!
# The head-row residuals, and the fine-grained list loses nothing

* `HeadResidualOpen τ` is the head row in worker G's residual form (`headBill_plain_le`): the
  table average and the two residuals of `paper_fits` against the joint and local head
  allowances. It implies `HeadRowOpen τ` (`headRow_of_residual`).
* `fine_of_final`: conversely, `PaperFinalOpen` implies `FineOpen`, taking the exact loss and
  restoration as budgets, the exact path and head deficits as transfers, and the optimal tour
  for all three tours. With `paperFinal_of_fine` this gives `fine_iff_final`: the finer list is
  exactly as strong as the official one, so splitting it adds no assumption.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 4000000

section Head
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- **Open obligation (the head row after its exterior bill; worker G, with the table average
from worker A).** The table average plus the residuals `c_Q·∑ removedPhi` (regions whose own set
is removed) and `c_Q·∑ price·smallPart` (the small deductions `d⁺`), minus the joint and local
terms of the head allowance and the separate allowances, is at most the transfer `τ`. -/
def HeadResidualOpen (hc : IsMetric c) (L : D.Schedules hx) (tab : Retention.Table) (τ : ℝ) :
    Prop :=
  (gamma:ℝ)*(tab.average) +
    (cQ:ℝ)*∑ R : D.Region, L.removedPhi R +
    (cQ:ℝ)*∑ R : D.Region, R.price*L.smallPart R -
    ((mu:ℝ)*gamma*(L.exterior) + 2*(gamma:ℝ)*chargeTotal hc D.u (roots c (Fin.last n)) +
      (poleCost:ℝ)*(3/2-tourOpt c+precision) +
      (Ggap:ℝ)*skippedExcess hc x D.u +
      bill hc D.u L.removals (fun U => Child.joint (Grid.excess x U) +
        (gamma:ℝ)*Child.localTerm (Child.coeff (Grid.excess x U)) (Grid.excess x U))) ≤ τ

/-- G's residual form gives the head row (`headBill_plain_le`). -/
theorem headRow_of_residual (hc : IsMetric c) (L : D.Schedules hx) (tab : Retention.Table)
    {τ : ℝ} (h : HeadResidualOpen hc L tab τ) : HeadRowOpen hc tab L L.plainScore τ :=
  (PricedHead.headBill_plain_le hc L tab).trans h

end Head

set_option maxHeartbeats 1000000 in
/-- **The finer list loses nothing.** The official obligations give the fine-grained ones:
exact budgets and transfers, and the optimal tour for the three tours. -/
theorem fine_of_final (h : PaperFinalOpen) : FineOpen := by
  intro n large c x hc hx rc rx unit K₀ ht size tight low ext g s hs event good
    D L m full test middle direct fee site T hT W score
  obtain ⟨dense,C,tab,need,paid⟩ := h large c x hc hx rc rx unit K₀ ht size tight low ext s hs
    event good full test middle direct fee site T hT W score
  have opt : TourAt c (tourOpt c) := optimal_tour (by omega)
  have best : TourAt c (3/2 + m.D s - totalScore W hc (m.H s)) :=
    by_score W (by omega) hc unit ht
  have hb := tourOpt_le hc best
  have gain : tourGain hc W (m.H s) (m.D s) (tourOpt c) =
      3/2 + m.D s - tourOpt c - totalScore W hc (m.H s) := by
    unfold tourGain
    exact max_eq_right (by linarith only [hb])
  refine ⟨dense,C,tab,
    fun z => (Column.J:ℝ) * (paperPoolAt hc C L ht z).loss
      ((C.fullPrescription K₀).links L hc ht).ledger.m,
    fun z => ∑ U ∈ Purchase.Offer.PrimaryFlow.Program.tails (paperDiagramAt hc C L ht (by omega) z),
      tailUnitPos (paperDiagramAt hc C L ht (by omega) z) (paperPoolAt hc C L ht z) U *
        Purchase.Offer.PrimaryFlow.Program.volumeCap x (Fin.last n) z U,
    ((C.fullPrescription K₀).links L hc ht).path -
      pathAllowance hc ((C.fullPrescription K₀).links L hc ht) W (fun _ _ => 0),
    PricedHead.headBillAt hc L tab L.plainScore,
    tourOpt c, tourOpt c, tourOpt c,
    fun z _ _ => le_rfl, fun z _ _ => le_rfl, fun z hz hcut => need z hz hcut,
    ?_, le_rfl, opt, opt, opt, ?_⟩
  · unfold PathRowOpen
    linarith only
  · unfold PricedPaidOpen at paid
    rw [pricedBill_rows] at paid
    have e := optimal_eq_guaranteed hc W (m.H s) (m.D s)
    unfold PairToursOpen
    rw [gain]
    linarith only [paid,e]

/-- **The finer list is exactly the official one.** -/
theorem fine_iff_final : FineOpen ↔ PaperFinalOpen :=
  ⟨paperFinal_of_fine,fine_of_final⟩

end Reservations.Assembly
