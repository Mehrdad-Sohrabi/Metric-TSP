import CloudJointRefundData
import CloudWallStock
import CloudFlexStaticPre
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The component following a pair removal can be found by a search in the
ordinary prefix. The isolation property prevents the search leaving it. -/

namespace Reservations.Paper.Cable.Mate.Refund
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
set_option maxHeartbeats 1800000
set_option maxRecDepth 10500
open PriorityRefund OldRows SmallCut Paths.Graphic

def position (b : Due.Trial) (w : Due.Entry) :=
  (OldRows.sequence b.1.2).getD w.1.1.2.1 default

def territory (b : Due.Trial) (w : Due.Entry) :=
  let a := b.1
  PathBoard.span a.1.1.1 (OldRows.prior a.1.1 (OldRows.sequence a.2) (position b w)) w.2.1.1

def bypassed (b : Due.Trial) (w : Due.Entry) (e : Index) :=
  w.2.2.2.1 && decide (time b.1 e = w.1.1.2.1 + 1) && hit (territory b w) e

def denials (b : Due.Trial) (w : Due.Entry) :=
  ((indices b.1.1.1.1).filter (bypassed b w)).map fun e => (w.1.1.1,e)

def make (b : Due.Trial) (Y : Forest) : Input :=
  ((b,Y),(Due.entries b).flatMap (denials b))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {i : Fin L.m} {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {a : OldRows.Program} {s : OldRows.Sample} {u v : Fin (n+1)} {e : Index}
  {rx : RationalData x} {b : Due.Trial} {Y : Forest}
  {j : ℤ} {f : Edge L} {D : Finset (Piece (n+1))} {w : Due.Entry}
attribute [local irreducible] Assembly.Discount.levels Assembly.Discount.activeSpokes
  Due.entries OldRows.sequence OldRows.arranged OldRows.prior time


theorem position_spec (ok : Good W b.1) (fit : Due.Fits (A j) hh f w) :
    At W (OldRows.code L) f.1 (position b w) := by
  obtain ⟨g,eq,hg⟩ := ok.table.listing.listing
  rw [position,fit.site,eq]
  simpa [List.getD_eq_getElem?_getD,f.1.isLt] using hg f.1

theorem territory_spec (ok : Good W b.1) (fit : Due.Fits (A j) hh f w)
    (hd : L.Block f.1 D) (mem : f.2 ∈ D) :
    Side (D.biUnion id) (territory b w) := by
  have rep := ok.table.listing.prior (v:=b.1.1.1) (position_spec ok fit) ok.count ok.cost
  have wf : L.pre f.1 ⊆ TSPGap.edgeFinset (n+1) := fun _ h => (mem_filter.mp h).1
  intro z
  simp only [territory,ok.count,PathBoard.span,List.mem_filter,List.mem_range,z.isLt,true_and,
    PathBoard.touchesCity,PathBoard.any_vertex,Bool.and_eq_true,PathBoard.search_spec wf rep,
    List.contains_iff_mem]
  simp only [←mem_members,fit.child]
  constructor
  · rintro ⟨a,ha,reach⟩
    refine Bands.propagate_reachable reach (fun y => y ∈ D.biUnion id)
      (mem_biUnion.mpr ⟨_,mem,ha⟩) ?_
    intro x y hx hy
    exact by_contra fun hn => hd.isolated (edgeGraph_adj.mp hy).1
      (mem_cutEdges_pair.mpr (.inl ⟨hx,hn⟩))
  intro hw
  obtain ⟨a,ha⟩ := ((L.site f.1).mem_children.mp (hd.child mem)).1.nonempty
  exact ⟨a,ha,block_pre hd (mem_biUnion.mpr ⟨_,mem,ha⟩) hw⟩

theorem cheap_iff (fit : Due.Fits (A j) hh f w) :
    w.2.2.2.1 = true ↔ (A j).premium f < h := by
  rw [fit.cheap]
  change f ∈ (A j).P.contacts.filter (fun g => (A j).premium g < h) ↔ _
  rw [mem_filter,and_iff_right fit.mem]

theorem bypassed_iff (ok : Good W b.1) (fit : Due.Fits (A j) hh f w)
    (hd : L.Block f.1 D) (mem : f.2 ∈ D) (u v : Fin (n+1)) :
    bypassed b w (u.val,v.val) = true ↔
      ((A j).premium f < h ∧ L.stage s(u,v) = f.1.val + 1) ∧
        s(u,v) ∈ cutEdges (D.biUnion id) := by
  rw [bypassed,Bool.and_eq_true,Bool.and_eq_true,cheap_iff fit,fit.site,
    decide_eq_true_eq,hit_spec (territory_spec ok fit hd mem)]
  refine and_congr_left fun hc => ?_
  have ne : u ≠ v := by
    simpa [TSPGap.edgeFinset] using cutEdges_subset_edgeFinset'' _ hc
  rw [time_eq ok ne]

end
end Reservations.Paper.Cable.Mate.Refund
#print axioms Reservations.Paper.Cable.Mate.Refund.bypassed_iff
