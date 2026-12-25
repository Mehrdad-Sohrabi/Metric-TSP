import Reservations.CloudRestoreStock
import Reservations.SiteRootPayments
import Reservations.WallTails
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A bound on tail stock by incident attachment volume -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 9400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T K₀ : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n}
  (hc : IsMetric c) (hK : IsKruskal (-c) K₀) (hn2 : 2 ≤ n)
  (hT : IsKruskal (-c) T) (root : Fin n)
local notation "sched" => HeadSite.everyEdge d hx
local notation "por" => portionAt (T := T) C (sched) hc hK

theorem tail_stock {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
    (U : Piece n) :
    PrimaryFlow.inStock (headDiag hn C hc hn2 hT root
      (chainHeads_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) C (por) hT root))
      (chainPoolAt hn (keep := keep) (htop := htop) (hsingle := hsingle) C (sched) hc hK hT root)
      (Family.lift U) ≤ HeadSite.inbound C U := by
  let heads := chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C (por) hT root
  let m := ((C.fullPrescription T).links (sched) hc hK).ledger.m
  let pool := chainPoolAt hn (keep := keep) (htop := htop) (hsingle := hsingle) C (sched) hc hK hT root
  have hnn : ∀ i e, 0 ≤ (por) i e :=
    fun _ e => ((C.fullPrescription T).links (sched) hc hK).nn _ e
  have bound (dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card))) :
      Twins.volume (pool.a dd) ≤ m dd.1 := by
    change Twins.volume (poolFlow root heads (rootFree heads root (por)) dd) ≤ ∑ e, (por) dd.1 e
    exact (pool_volume _ (rootFree_nn hnn) dd).trans
      (sum_le_sum fun e _ => rootFree_le hnn _ _)
  refine le_trans (b := ∑ dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card)),
      if paperTail C (T := T) dd = Family.lift U then m dd.1 else 0) ?_ ?_
  · unfold PrimaryFlow.inStock headDiag
    refine sum_le_sum fun dd _ => ?_
    rw [fixed_tail hn C hc (por) hn2 hT root]
    split
    · exact bound dd
    exact le_rfl
  rw [Fintype.sum_prod_type,Fin.sum_univ_add]
  have free (k : Fin (zeroEdges c T).card) :
      m (Fin.natAdd (Fintype.card C.Edge) k) = 0 := by
    change ∑ e, ((C.fullPrescription T).links (sched) hc hK).portion
      (Fin.natAdd (Fintype.card C.Edge) k) e = 0
    exact sum_eq_zero fun e _ => portion_free C (sched) hc hK k e
  have zero : (∑ k : Fin (zeroEdges c T).card, ∑ b : Bool,
      if paperTail C (T := T) (Fin.natAdd (Fintype.card C.Edge) k,b) = Family.lift U then
        m (Fin.natAdd (Fintype.card C.Edge) k) else 0) = 0 := by simp [free]
  rw [zero,add_zero]
  unfold HeadSite.inbound HeadSite.atChild
  refine le_of_eq (sum_congr rfl fun j _ => ?_)
  have paid : m (Fin.castAdd _ j) = HeadSite.volume (adjOf C j) := by
    rw [show m (Fin.castAdd _ j) = _ from HeadSite.paid_volume C (sched) hc hK (T := T) j,
      ite_eq_left (HeadSite.every_accept _)]
  rw [Fintype.sum_bool]
  simp only [paperTail,paperSide,Fin.addCases_left,Bool.not_true,Bool.not_false,
    HeadT1.lift_inj.eq_iff,HeadSite.edgeCredit,and_true,sideOf,adjOf]
  erw [paid]
  rfl

theorem proc_stock (rule : RetRule n) (z : ℝ) (U : Piece n) :
    PrimaryFlow.inStock (headDiag hn C hc hn2 hT root
      (procChainSpec hn C (sched) hc hK hT root rule z))
      (procChainPool hn C (sched) hc hK hT root rule z)
      (Family.lift U) ≤ HeadSite.inbound C U :=
  tail_stock hn C hc hK hn2 hT root U

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.proc_stock

namespace Reservations.Laminar.HeadSite
open RecursiveTSP TSPGap Grid
theorem stock_inbound_le {n : ℕ} {c x : Vec n} {d : Bands c x}
    (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx) (U : Piece n) :
    inbound C U ≤ outbound C L U + atChild C (fun _ V => V ∈ L.removals) U := by
  rw [← inbound_other C L U]
  exact le_of_eq (by ring)
end Reservations.Laminar.HeadSite
