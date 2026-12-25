import Reservations.PathPriceRun

/-!
# Section 6, pricing the unedited path forest at all regions

Both searches precede every test assignment. The heavy terms below
use precisely the bill of the covering-tree comparison. The separate
unit price, LP premiums, attachment count, C_LP and D_pre are sums
over the actual path forest and its original link labels.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic Paths.Polygon.Problem
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} (S : ∀ R, (L.localPlan R).PriceSeed)

structure PriceFamily (L : d.Schedules hx) (S : ∀ R, (L.localPlan R).PriceSeed) where
  bases : Blocks L
  search : ∀ R, PriceRun (S R) (bases R)

namespace PriceFamily

theorem exists_bound (full : ∀ R, (L.localPlan R).Full) :
    ∃ P : PriceFamily L S, ∀ R, (P.search R).Bound := by
  choose B P hp using fun R => (S R).run hx (full R)
  exact ⟨⟨B,P⟩,hp⟩

variable {S} (P : PriceFamily L S)

abbrev Directions := ∀ R, RegionalDirections (P.bases R) (P.search R).tree

def admissible (D : P.Directions) := ∀ R, (D R).funded (S R).book

theorem exists_assignment (full : ∀ R, (L.localPlan R).Full) :
    ∃ D : P.Directions, P.admissible D := by
  choose D hD using fun R => (P.search R).get_assignment hx (full R)
    (fun _ _ => ∅) (fun _ => ∅)
  exact ⟨D,hD⟩

def path (D : P.Directions) (G : d.Region → Edges n) : Blocks.DirectionPlan P.bases :=
  ⟨fun R => (P.search R).tree,D,G⟩

def paid := ∑ R, (P.search R).paid
def units := ∑ R, R.price*((P.search R).tree.card:ℝ)
def available (L : d.Schedules hx) (S : ∀ R, (L.localPlan R).PriceSeed) :=
  ∑ R, R.price*∑ e ∈ (L.localPlan R).F, (S R).book.available x e
def attachments (L : d.Schedules hx) := ∑ R, R.price*(L.localPlan R).attachmentCount
def selected := ∑ R, R.price*(P.search R).selected
def chordSaving := ∑ R, R.price*(P.search R).chordSaving
def previous (D : P.Directions) (G : d.Region → Edges n) :=
  ∑ R, R.price*(P.search R).previous (D R) (G R)

def allowance (D : P.Directions) (G : d.Region → Edges n) :=
  P.units + available L S + (η*ρ)*P.selected +
  paperStop*(2*Nsites L + (L.missing/2-L.bridgeCredit)) +
  ρ*(L.bridgeCredit + (P.path D G).bill.net + (L.QO + L.QC) + L.HO)

theorem priced (hp : ∀ R, (P.search R).Bound)
    (D : P.Directions) (hd : P.admissible D) (G : d.Region → Edges n) :
    P.paid + paperStop*attachments L + P.chordSaving + P.previous D G ≤ P.allowance D G := by
  have he : (P.path D G).bill.net =
      ∑ R, R.price*((D R).regionBill (G R)).net := by
    simp only [Blocks.DirectionPlan.bill,path,TestBill.net_total,TestBill.net_scale]
  rw [allowance,he,site_reindex]
  unfold paid attachments chordSaving previous units available selected Schedules.missing
    Schedules.bridgeCredit Schedules.QO Schedules.QC Schedules.HO Schedules.sumFinal
  simp only [mul_sum,sum_div,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun R _ => ?_
  have h := hp R (D R) (G R) (hd R)
  unfold BlockTrees.common at h
  unfold PriceRun.selected
  simp only [← mul_sum]
  linarith only [h]

end PriceFamily
end Reservations.Grid
#print axioms Reservations.Grid.PriceFamily.priced
