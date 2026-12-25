import CloudJointMatePostTime
import CloudJointMateRepair
import CloudWallDynamic
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Every scheduled piece gets a repair instruction in reverse switch order. -/

namespace Reservations.Paper.Cable.Mate.Post
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
open Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2250000
set_option maxRecDepth 12000
set_option quotPrecheck false

open SmallCut (members mem_members)

def special (p : Due.PinMenu) : Cable.Source :=
  let u := (Due.treeJob p).2.2
  (Mate.repair p.1.1 p.1.2 u,u,Receipt.pairs u (residual p.1.2 u))

def specials (b : Due.Trial) (E agenda : List Due.Entry) :=
  agenda.reverse.map fun a => special (Due.service b E a)

def finish (b : Due.Trial) (E : List Due.Entry) (Y : Forest)
    (agenda : List Due.Entry) (es : Rows) : Rows × List Cable.Source :=
  let kept := retained b.1 Y es
  (es ++ kept,specials b E agenda ++ receipts (Receipt.tariff b.1.1.1) kept (purchases b.1 Y))

noncomputable section
open scoped Classical
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {i : Fin L.m} {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {a : OldRows.Program} {Y : Forest} {es : Rows}
  {b : Due.Trial} {E agenda : List Due.Entry}
  {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T}
  {Z : ℤ → Piece (n+1) → Labels (n+1)}


attribute [local irreducible] Due.service Due.treeJob Mate.repair residual Receipt.pairs

local notation "ℱ" => family J A hh hc hT
local notation "ℛ" => Quotient.cartRun J A hh hT W hc Z (cart J A hh W)
local notation "σ" => Assembly.Discount.Cutoff.sequence J A hh hc hT

theorem special_spec {r : (ℱ).Index} {p : Due.PinMenu}
    (w : Due.Prepared W J A hh r.1.val r.2.val p) :
    ChoicesAt.Good (Assembly.Discount.Cutoff.repair J A hh hc hT r)
      ((ℱ).child r.1.val r.2.val) (betweenEdges ((ℱ).child r.1.val r.2.val)
        ((ℱ).rest r.1.val r.2.val)) (special p) := by
  have child : members (n+1) (Due.treeJob p).2.2 = (ℱ).child r.1.val r.2.val :=
    w.treeJob_spec.2.2
  have rest : members (n+1) (residual p.1.2 (Due.treeJob p).2.2) = (ℱ).rest r.1.val r.2.val :=
    (residual_eq _ w.desc).trans (by rw [child];rfl)
  have side : Side ((ℱ).child r.1.val r.2.val) (Due.treeJob p).2.2 := by
    intro i
    rw [←child,mem_members]
  have rem : Side ((ℱ).rest r.1.val r.2.val) (residual p.1.2 (Due.treeJob p).2.2) := by
    intro i
    rw [←rest,mem_members]
  exact ⟨repair_spec w.ok w.sim w.included w.desc hh child
    (Assembly.Discount.Cutoff.good J A hh hc hT r),side,Receipt.pairs_spec side rem⟩

theorem special_list (stock : Due.Stock J A hh E) (ok : OldRows.Good W b.1)
    (sim : Due.Simulates d J h b.2) {v : Assembly.Discount.Cutoff.Valid (ℱ) Z}
    (order : ∃ g, agenda = (List.finRange _).map g ∧
      ∀ i, Due.Assigned J A hh hc hT (g i) (σ i)) :
    ∃ row, specials b E agenda = (List.finRange (ℛ v).k).map row ∧
      ∀ i, ChoicesAt.Good ((ℛ v).extra.edge i) ((ℛ v).extra.U i) ((ℛ v).extra.S i) (row i) := by
  obtain ⟨g,eq,each⟩ := order
  refine ⟨fun i => special (Due.service b E (g i.rev)),?_,?_⟩
  · rw [specials,eq,←List.map_reverse,List.finRange_reverse,List.map_map,List.map_map]
    rfl
  intro i
  have prepared := stock.prepared ok sim (σ i.rev).1.property (each i.rev)
  exact special_spec (r:=σ i.rev) (hc:=hc) (hT:=hT) prepared

end
end Reservations.Paper.Cable.Mate.Post
#print axioms Reservations.Paper.Cable.Mate.Post.special_list
