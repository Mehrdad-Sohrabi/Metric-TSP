import CloudWallPinMenuTime
import CloudWallSmallest
import CloudJointMateGroveTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Recover the pinned contact and its exact child for the internal tree job. -/
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly.Discount.Cutoff Flex Flex.Measure SmallCut Cable Spokes
open Incidence.Plan.Interleaved Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1400000
set_option maxRecDepth 11000
set_option quotPrecheck false

def linkOf (a : Entry) := a.1.1.2.2
def pinned (p : PinMenu) := smallest linkOf (eligiblePins p) default
def treeJob (p : PinMenu) : Mate.Job := (p.1.2.1,p.1.2.2,(pinned p).2.1.1)

section
attribute [local irreducible] encPair encList encRat encNat encUnary encBool
attribute [local irreducible] smallest eligiblePins

theorem linkOf_poly : ComputableInPolyTime linkOf entryCode indexCode :=
  (id' (encIn:=entryCode)).fst'.fst'.snd'.snd'

theorem pinned_poly : ComputableInPolyTime pinned pinMenuCode entryCode :=
  (smallest_poly linkOf_poly default).comp eligiblePins_poly

attribute [local irreducible] pinned

theorem treeJob_poly : ComputableInPolyTime treeJob pinMenuCode paidCode := by
  have q := (id' (encIn:=pinMenuCode)).fst'.snd'
  exact q.fst'.prod (q.snd'.prod pinned_poly.snd'.fst'.fst')
end

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {J : Finset ℤ} {h : ℝ} {hh : h ∈ Set.Ioc 0 0.07204} {j : ℤ}
  {A : ∀ j, Board L j} {K : Piece (n+1)} {p : PinMenu}
namespace Prepared
variable (w : Prepared W J A hh j K p)
include w
local notation "R" => Board.physical w.call
local notation "B" => (A j)

theorem eligible (a) (ha : a ∈ eligiblePins p) :
    ∃ e ∈ (R).pinCandidates, Names e (linkOf a) := by
  obtain ⟨m,q⟩ := List.mem_filter.mp ha
  obtain ⟨e,he,v⟩ := w.labels.sound _ m
  exact ⟨_,(w.canPin_iff v he).mp q,v.named⟩

theorem covers (e) (he : e ∈ (R).pinCandidates) :
    ∃ a ∈ eligiblePins p, Names e (linkOf a) := by
  obtain ⟨f,hf,rfl⟩ := Board.decode (A:=A j) (hh:=hh) (K:=K) (mem_filter.mp he).1
  obtain ⟨a,ha,v⟩ := w.labels.complete _ hf
  exact ⟨a,List.mem_filter.mpr ⟨ha,(w.canPin_iff v hf).mpr he⟩,v.named⟩

theorem pinned_spec :
    ∃ e ∈ (B).available hh K, Fits (B) hh e (pinned p) ∧ (B).label e = (R).pin := by
  obtain ⟨m,least⟩ := smallest_record default w.eligible w.covers (R).pin_present
  obtain ⟨ha,hp⟩ := List.mem_filter.mp m
  obtain ⟨e,he,v⟩ := w.labels.sound _ ha
  refine ⟨e,he,v,((R).pin_eq ((w.canPin_iff v he).mp hp) ?_).symm⟩
  intro f hf
  obtain ⟨a,ha,u⟩ := w.covers f hf
  exact le_of_not_gt fun lt => least a ha
    ((cheaperLabel_iff (name:=linkOf) (a:=pinned p) (b:=a) v.named u).mpr lt)

theorem treeJob_spec : (treeJob p).1 = p.1.2.1 ∧ members (n+1) (treeJob p).2.1 = K ∧
    members (n+1) (treeJob p).2.2 = (A j).anchor hh K := by
  obtain ⟨e,he,v,eq⟩ := w.pinned_spec
  refine ⟨rfl,w.desc.2,?_⟩
  change members (n+1) (pinned p).2.1.1 = _
  rw [v.child,Board.anchor,dite_eq_left w.call,Board.pinCell,←eq]
  exact ((B).mark_label v.mem).symm
end Prepared
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Prepared.treeJob_spec
#print axioms Reservations.Paper.Due.treeJob_poly
