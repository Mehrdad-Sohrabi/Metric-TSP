import CloudKeepPrimary
import CloudKeepMargins
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Visible mass and positive increments at a deletion

The current set is the remainder together with the two removed ends.
Duplicate codes for the same set do not affect the budget.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Bands.Region.Schedule
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def liveAt (p : Location) := p.1.1 :: p.1.2 :: p.2.1
def exposure (v : Rate) (F : Cells) (p : Arc) :=
  if listedIn v.1.1 F p.2 && adjacent v p then pair v.1 p else link v p

def clock (v : Rate) (p : Location) (F : Cells) (U : Cell) :=
  border v.1 U - ((distinctCells v.1.1 (liveAt p)).map (fun V => exposure v F (U,V))).sum

def threshold (a : ℚ) := min a (scQ * (1-a))

def increment (v : Rate) (p : Location) (F : Cells) (U : Cell) :=
  let t := clock v p F U
  let m := link v (p.1.1,U) + link v (p.1.2,U)
  max 0 (threshold (t+m)-threshold t)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {cs xs : List ℚ} {s : ℚ} {p : Location} {t : Region.Step n}
    {F : Cells} {U : Cell} {q : Region.Schedule R R.children}

theorem AtStep.liveAt_eq (hp : AtStep t p) (ht : t.Available R) :
    ((liveAt p).map (members n)).toFinset = t.live := by
  ext A
  simp only [liveAt,List.map_cons,List.toFinset_cons,hp.first,hp.second,hp.rest,mem_insert,
    Region.Step.rest,mem_erase]
  by_cases h : A = t.U
  · subst A
    simp [ht.left]
  by_cases h' : A = t.V
  · subst A
    simp [ht.right]
  simp [h,h']

local notation "rate" => ((n,cs,xs),s)

theorem Context.exposure_eq (h : Context R cs xs s)
    (hf : (F.map (members n)).toFinset = q.final)
    (a : Arc) (hu : members n a.1 ∈ R.children) (hv : members n a.2 ∈ R.children) :
    (exposure rate F a : ℝ) = q.visible (members n a.1) (members n a.2) := by
  have goal : (listedIn n F a.2 && adjacent rate a) = true ↔
      members n a.2 ∈ q.final ∧ R.graph.Adj (members n a.1) (members n a.2) := by
    rw [Bool.and_eq_true,h.adjacent_iff,listedIn_iff,← hf,List.mem_toFinset,List.mem_map]
  rw [exposure,Region.Schedule.visible]
  split
  next hs =>
    rw [ite_eq_left (goal.mp hs)]
    exact pair_eq h.solution _ (R.children_disjoint hu hv (goal.mp hs).2.1)
  next hs =>
    rw [ite_eq_right (mt goal.mpr hs)]
    exact h.link_eq a

theorem Context.clock_eq (h : Context R cs xs s) (hp : AtStep t p) (ht : t.Available R)
    (hf : (F.map (members n)).toFinset = q.final) (hu : members n U ∈ q.final) :
    (clock rate p F U : ℝ) = q.time (members n U) t.live := by
  rw [clock,Rat.cast_sub,border_eq h.solution,Region.Schedule.time]
  exact congrArg (fun y => cutSum x (members n U) - y)
    (distinct_sums _ (hp.liveAt_eq ht) _ _ fun V hv =>
      h.exposure_eq hf (U,V) (q.final_sub hu) (ht.sub hv))

theorem threshold_eq (a : ℚ) : (threshold a : ℝ) = Incidence.tau thresholdQ a := by
  rw [threshold,scQ]
  push_cast
  rfl

theorem Context.increment_eq (h : Context R cs xs s) (hp : AtStep t p) (ht : t.Available R)
    (hf : (F.map (members n)).toFinset = q.final) (hu : members n U ∈ q.final) :
    (increment rate p F U : ℝ) = q.rise thresholdQ (members n U) t := by
  simp only [increment,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,threshold_eq,Rat.cast_add,
    h.link_eq,hp.first,hp.second,h.clock_eq hp ht hf hu]
  rfl

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Context.increment_eq
