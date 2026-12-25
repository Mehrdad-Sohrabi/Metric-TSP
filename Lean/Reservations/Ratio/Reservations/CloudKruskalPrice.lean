import Reservations.CloudKruskalLedger
import Reservations.PathTriadPremium

/-! # Pricing the transferred forest with the prescribed basis optimizer -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H T F : Labels q.final.card} {e p : Label q.final.card}
  {S : q.PriceSeed} {B : q.BlockTrees}

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
  (N : q.BranchBatch (B.heavy J) (q.portion P.tree J) J)
  (L : q.RimSelection J (q.portion P.tree J))

theorem transferred_comparison (hx : x ∈ subtourLP n) (hq : q.Full)
    (hsat : A.Saturated) (f : Forest F (q.heavyPool J)) (keep : L.base ∪ L.fixed ⊆ F) :
    B.optimize.choose.prescribedLoss J + N.outsideLoss +
      (∑ e ∈ (L.E \ F) ∪ L.fixed, L.activeM e) + (∑ e ∈ L.E, L.activeMiddle e) ≤
      P.baseBill A G J + q.hardLoss J + ∑ U ∈ N.owners, N.shiftedDue U := by
  have hj := N.path.rel
  have hb := (mem_filter.mp hj.1).1
  let b := A.blocks J hj.1
  have first := N.path.first
  obtain ⟨E,g⟩ := b.dirs.transfer_exists hj first N.path.tree N.path.keeps
    (hsat J hj.1) f (L.trial_sub.trans keep)
  have locked : B.locked J ⊆ F :=
    inter_subset_right.trans (L.inside.trans (subset_union_left.trans keep))
  have hd := B.optimize.choose_spec.exchanged hb f locked
  have bill := N.outside_transferred b G g hx hq (hsat J hj.1)
  have cost := g.freed_ends L hx hj first N.path.tree N.path.keeps
  rw [baseBill,RegionalDirections.blockBill,dite_eq_left hj.1]
  unfold b at bill
  linarith only [hd,bill,cost]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.transferred_comparison
