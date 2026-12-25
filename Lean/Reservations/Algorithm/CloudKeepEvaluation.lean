import CloudKeepPrimary
import CloudKeepPolicy
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Trial rates and excesses from the step's component, endpoints and LP vector -/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
set_option maxHeartbeats 1650000
set_option maxRecDepth 7500

abbrev Evaluation := Rate × Location × Cells × Cells

def chargeB (g : Evaluation) :=
  let v := g.1.1
  let p := g.2.1
  border v p.1.1 - pair v p.1 - pair v (p.1.1,p.2.2.flatten)

def trialRate (g : Evaluation) := 1 - pair g.1.1 g.2.1.1 - chargeB g

def difference (g : Evaluation) :=
  let v := g.1.1
  let p := g.2.1
  border v p.1.2 - pair v p.1 - chargeB g - pair v (p.1.2,p.2.2.flatten)

def excess (g : Evaluation) (U : Cell) := border g.1.1 U - 2

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation}

structure Snapshot (L : d.Schedules hx) (i : Fin L.m) (g : Evaluation) : Prop where
  size : g.1.1.1 = n
  ctx : Context (L.site i) g.1.1.2.1 g.1.1.2.2 g.1.2
  atStep : AtStep (L.step i) g.2.1
  children : (g.2.2.1.map (members n)).toFinset = (L.site i).children
  final : (g.2.2.2.map (members n)).toFinset = (L.localPlan (L.site i)).final

namespace Snapshot
variable (h : Snapshot L i g)
include h

theorem flatten : members n g.2.1.2.2.flatten = L.C i := by
  ext u
  rw [Bands.Schedules.C,← h.atStep.component]
  simp only [mem_members,List.mem_flatten,mem_biUnion,List.mem_toFinset,List.mem_map,id_eq]
  constructor
  · rintro ⟨U,hU,hu⟩
    exact ⟨_,⟨U,hU,rfl⟩,mem_members.mpr hu⟩
  rintro ⟨_,⟨U,hU,rfl⟩,hu⟩
  exact ⟨U,hU,mem_members.mp hu⟩

theorem border_eq' (U : Cell) :
    (border g.1.1 U : ℝ) = cutSum x (members n U) :=
  (congrArg (fun n => (border (n,g.1.1.2) U:ℝ)) h.size).trans (border_eq h.ctx.solution _ _)

theorem excess_eq (U : Cell) : (excess g U:ℝ) = cutSum x (members n U) - 2 := by
  rw [excess,Rat.cast_sub,Rat.cast_ofNat,h.border_eq']

theorem pair_eq' (p : Arc) (hd : Disjoint (members n p.1) (members n p.2)) :
    (pair g.1.1 p : ℝ) = pairSum x (members n p.1) (members n p.2) :=
  (congrArg (fun n => (pair (n,g.1.1.2) p:ℝ)) h.size).trans (pair_eq h.ctx.solution _ hd)

theorem pair_ends :
    (pair g.1.1 g.2.1.1:ℝ) = pairSum x (L.U i) (L.V i) := by
  rw [h.pair_eq',h.atStep.first,h.atStep.second]
  · rfl
  rw [h.atStep.first,h.atStep.second]
  exact L.UV_disjoint i

theorem b_eq : (chargeB g:ℝ) = (L.trial i).b := by
  have off : Disjoint (members n g.2.1.1.1) (members n g.2.1.2.2.flatten) := by
    rw [h.atStep.first,h.flatten]
    exact (L.avail i).leftC
  simp only [chargeB,Rat.cast_sub,h.border_eq',h.atStep.first,h.pair_ends,h.pair_eq' (g.2.1.1.1,g.2.1.2.2.flatten) off,h.flatten]
  rfl

theorem trialRate_eq : (trialRate g:ℝ) = (L.trial i).z := by
  rw [trialRate,Rat.cast_sub,Rat.cast_sub,Rat.cast_one,h.pair_ends,h.b_eq]
  rfl

theorem difference_eq :
    (difference g:ℝ) = mateDifference x (L.step i) := by
  have off : Disjoint (members n g.2.1.1.2) (members n g.2.1.2.2.flatten) := by
    rw [h.atStep.second,h.flatten]
    exact (L.avail i).disjoint_C (mem_insert_of_mem (mem_singleton_self _))
  simp only [difference,Rat.cast_sub,h.border_eq',h.atStep.second,h.pair_ends,h.b_eq,
    h.pair_eq' (g.2.1.1.2,g.2.1.2.2.flatten) off,h.flatten]
  rfl

end Snapshot
end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Snapshot.trialRate_eq
#print axioms Reservations.Paper.Flex.Measure.Snapshot.difference_eq
