import Reservations.PathCoveringBill

/-!
# Proposition 6.1 from the remaining heavy-path estimates

The exchanged heavy forest is optimized block by block. We retain
the actual decrease in its deficit as X_F and can charge any valid
exchange against that decrease. The local rank term is exactly
r_I + Y + 2f Z_c - C_max - C_I.
-/
noncomputable section
namespace Reservations.Grid.Blocks
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Bands Region.Schedule
open Paths.Global Paths.Graphic
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {K T : Labels n} (B : Blocks L)

def optimized : Blocks L := fun R => (B R).optimize.choose

theorem preserves (R : d.Region) {J} (hj : J ∈ (L.localPlan R).blocks.blocks) :
    (B R).locked J ⊆ (B.optimized R).heavy J :=
  (B R).optimize.choose_spec.preserve _ hj

def exchangeGain := L.fixedLoss B - L.fixedLoss B.optimized

theorem exchangeGain_nn : 0 ≤ B.exchangeGain := by
  rw [exchangeGain,sub_nonneg,Schedules.fixedLoss,Schedules.fixedLoss]
  refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (d.positive R.level).le
  rw [Schedules.specified,Schedules.specified,(B.optimized R).fixed_sum,(B R).fixed_sum]
  exact sum_le_sum fun J hj => (B R).optimize.choose_spec.improves hj

theorem exchangeGain_ge (A : Blocks L) (ha : ∀ R, ∀ J ∈ (L.localPlan R).blocks.blocks,
    (B R).locked J ⊆ (A R).heavy J) :
    L.fixedLoss B - L.fixedLoss A ≤ B.exchangeGain := by
  refine sub_le_sub_left ?_ _
  rw [Schedules.fixedLoss,Schedules.fixedLoss]
  refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (d.positive R.level).le
  rw [Schedules.specified,Schedules.specified,(B.optimized R).fixed_sum,(A R).fixed_sum]
  exact sum_le_sum fun J hj => (B R).optimize.choose_spec.exchanged hj ((A R).basis J hj) (ha R J hj)

def ledgerFor (g : Ledger) : Ledger :=
  {g with rank := B.rankCharge, XF := B.exchangeGain, marks := L.markSum, Va := L.articulationDraw}

theorem paper_comparisons (C : ChildTrees d) (sub : ∀ R, (B.optimized R).lift ⊆ C.tree R)
    (hc : IsMetric c) (ht : IsKruskal (-c) K) (M : Finset (Fin (C.fullPrescription K).count))
    (W : Schedules.Realized L T) (r : Fin n) (g : Ledger) (u : TourTerms)
    (prescribed : L.fixedLoss B ≤ g.W + (L.QO + L.QC) + g.U + L.HO - g.Dplus +
      2*(Column.f:ℝ)*B.totalSkipped)
    (tour : TourWitness (((C.fullPrescription K).withMid M).links L hc ht) W L.sideContacts g u)
    (localPrice : B.rankCharge + (1+Paths.Global.T)*g.U + g.move + (Column.R:ℝ)*L.markSum +
      cs*g.affected ≤ (Column.R:ℝ)*L.termRank + qE*L.QC + L.articulationDraw + L.extra +
      B.exchangeGain + g.XP + L.childE + wi*(L.HO + 2*rootCharge hc d r))
    (edits : τ*g.edit ≤ ordinaryPay L) :
    PaperComparisons hc (((C.fullPrescription K).withMid M).links L hc ht) W r (B.ledgerFor g) u :=
  ⟨B.path_tree B.optimized C sub hc ht M _ _ _ B.exchangeGain prescribed
    (by rw [exchangeGain]; linarith),
    ⟨tour.total,tour.triangle,tour.tokens,tour.tour⟩,localPrice,edits⟩

end Reservations.Grid.Blocks
#print axioms Reservations.Grid.Blocks.paper_comparisons
