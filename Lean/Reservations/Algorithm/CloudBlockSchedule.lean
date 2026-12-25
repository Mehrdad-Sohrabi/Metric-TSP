import Reservations.JointFixed
import CloudFlexBOrdered
import CloudFlexBRegion
import Reservations.CloudBlockPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The path estimate for the forest produced by the priority scan. -/
noncomputable section
namespace Reservations.Paper.Basis
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Grid Grid.PriceFamily Grid.PriceFamily.Played Review
set_option maxHeartbeats 5200000
set_option maxRecDepth 12000

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {T K : Labels (n+1)} (W : Schedules.Realized L T)
    (A : Blocks L) (hA : ∀ R, Optimal (L.localPlan R) (A R)) (full : ∀ R, (L.localPlan R).Full)
local notation "F" => PriceFamily L (L.quoted (paperChords L))

include hA full in
theorem compatible :
    ∃ P : F, P.bases.Achieves A ∧ ∀ R, (P.search R).Bound := by
  choose B H hp hk using fun R => PriceSeed.run_like (A R) (L.quoted (paperChords L) R)
    (hA R).1 hx (full R)
  exact ⟨⟨B,H⟩,fun R => (hA R).2 (B R) (hk R),hp⟩

variable (hc : IsMetric c) (hn : 3 ≤ n+1) (ht : IsKruskal (-c) K)
    (unit : lpCost c x = 1)
    (tight : 1-(Column.margin:ℝ) < ∑ e ∈ K, c e)

include full hn tight unit in
theorem physical_path {P : F} {a : Played P W} {t : a.Tracking}
    (ha : P.bases.Achieves A) (hb : t.BidStrategy)
    (packets : uniform ≤ a.pairs.charges + a.pairs.finalCharges a.reply + 1/2)
    (C : ChildTrees d) (sub : ∀ R, (A R).lift ⊆ C.tree R) :
    ∃ mid : Finset (Fin (C.fullPrescription K).count),
      Assembly.MiddleSeparates C L (K:=K) mid ∧
      (let links := ((C.fullPrescription K).withMid mid).links L hc ht
       links.path - pathAt hc links W L.sideCredit uniform ≤
         -((Column.R:ℝ)*L.art) - atSites L (Paths.Global.improvement L)) := by
  have paid : a.afterBridges ≤ t.retainedReserve K hc (Fin.last n) := by
    refine t.retained_of_off_blocks hc (Fin.last n) unit ht full hb ?_
    intro R J _
    exact (P.search R).off_blocks_paid (a.dirs R) (a.pairs.earlier R) hx (full R)
      (ordinary L R) (a.funded R) (hb.saturated R) (hb.parallel R)
  have sub' : P.bases.ExtendsBy C := ⟨A,ha,sub⟩
  have mst : uniform ≤ (∑ e ∈ K, c e) + lpCost c x / 2 := by
    rw [unit,uniform]
    linarith only [tight]
  obtain ⟨g,u,cost,lo⟩ := t.flexPaidPrice hn hc (Fin.last n) ht full hb.soft paid C sub' mst
    (by rw [unit]; exact packets)
  exact ⟨P.bases.flexMiddleSet K sub',P.bases.flexMiddle_not_attach K sub',
    paper_path_transfer cost full lo⟩

end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.compatible
#print axioms Reservations.Paper.Basis.physical_path
