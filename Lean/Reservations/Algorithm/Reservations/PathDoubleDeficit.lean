import Reservations.PathDoubleLedger

/-!
# Two strings, the exact deficit remaining on a terminal entry

Each grouped link is charged at its cap. Keep the difference from
the permitted debit so that the same difference may be used when
the covering basis exchanges that link for the omission.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.OrientedBlock
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T : Labels q.final.card}
  {e : Label q.final.card} {U : Piece n}

def marginAt (b : q.OrientedBlock J H T) (e : Label q.final.card) :=
  (Column.f:ℝ) + q.loss (b.dirs.owner e) + surcharge x (b.dirs.peer e) - (1-q.cap e)

def unusedAt (b : q.OrientedBlock J H T) := ∑ e ∈ b.groupEdges, b.marginAt e

namespace Single
variable {b : q.OrientedBlock J H T} (s : b.Single)

theorem omitted_deficit (hx : x ∈ subtourLP n) (hq : q.Full) :
    1-q.cap s.p ≤ (Column.f:ℝ) + q.loss s.o + surcharge x s.v := by
  rw [cap,q.oriented_mass s.actual]
  have h := q.raw_deficit hx hq s.hj.1 s.ho s.edge
  change 1 - min 1 (pairSum x s.o s.v) ≤ _
  rw [face] at h
  linarith only [h]

theorem omitted_mass (hx : x ∈ subtourLP n) (hq : q.Full) :
    1-(Column.fH:ℝ) ≤ Incidence.mass x q.U s.p + q.loss s.o := by
  have h := s.omitted_deficit hx hq
  unfold cap at h
  have hs : surcharge x s.v ≤ (Column.fH:ℝ) - Column.f := by
    unfold surcharge
    have ht : Incidence.paperPolicy.threshold (cutSum x s.v - 2) ≤ (Column.fH:ℝ) := by
      unfold Incidence.Policy.threshold
      split
      · exact Incidence.paperPolicy.ordered.trans Incidence.paperPolicy.ordered'
      split
      · exact Incidence.paperPolicy.ordered'
      exact le_rfl
    exact sub_le_sub ht le_rfl
  linarith only [h,hs,min_le_right (1:ℝ) (Incidence.mass x q.U s.p)]

include s in
theorem margin_nn (hx : x ∈ subtourLP n) (hq : q.Full) (he : e ∈ b.groupEdges) :
    0 ≤ b.marginAt e := by
  obtain ⟨he,_⟩ := mem_filter.mp he
  have h := q.raw_deficit hx hq s.hj.1 (b.dirs.ordinary _ he) (b.dirs.usable_end _ he)
  rw [marginAt,cap,q.oriented_mass (b.dirs.actual _ he)]
  rw [face] at h
  linarith only [h]

include s in
theorem group_price :
    b.groupCost + b.unusedAt ≤ 2*(Column.f:ℝ) + b.groupLoss + b.groupRise := by
  have ht := mul_le_mul_of_nonneg_right (show (b.groupEdges.card:ℝ) ≤ 2 by
    exact_mod_cast s.capacity) (show 0 ≤ (Column.f:ℝ) from Incidence.paperPolicy.nonneg)
  simp only [groupCost,groupLoss,groupRise,unusedAt,marginAt,sum_sub_distrib,
    sum_add_distrib,sum_const,nsmul_eq_mul] at *
  linarith only [ht]

theorem spare (G : Edges n) (hx : x ∈ subtourLP n) (hq : q.Full) :
    q.hardLoss J - b.groupLoss + q.loss s.o + surcharge x s.v + b.unusedAt ≤
      (b.bill G).net + q.blockLosses J + q.hardLoss J + q.overcharge J +
      2*(Column.f:ℝ) - ∑ e ∈ H, (1-q.cap e) := by
  have ht : b.trialCost + b.groupCost = ∑ e ∈ H, (1-q.cap e) := by
    rw [trialCost,groupCost,sum_sdiff_eq_sub (show b.groupEdges ⊆ H from filter_subset _ _),
      sub_add_cancel]
  linarith only [ht,s.charged G hx hq,s.group_price]

end Single
end Reservations.Bands.Region.Schedule.OrientedBlock
#print axioms Reservations.Bands.Region.Schedule.OrientedBlock.Single.spare
