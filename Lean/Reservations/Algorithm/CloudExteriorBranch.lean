import CloudExteriorBound
import CloudExteriorClusters
import CloudSupportFloor
import CloudKeepExecute
import CloudKeepData
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The deterministic single-exit branch of the common list comparison -/
noncomputable section
namespace Reservations.Paper.Spread
open MetricTSP TSPGap Turing Turing.MultiTapeTM ShiftMachine Finset Bands.Schedules
open Reservations.Assembly Exterior.Trees
set_option maxHeartbeats 1800000
set_option maxRecDepth 12400

def singleBranch (p : Paper.Batch) : List (List ℕ) :=
  let z := p.2.1.1
  let d := z.1.2.2.1
  let s := z.1.2.2.2.2
  let n := Prim.cities (normalize d) - 1
  Exterior.Code.singleTours Exterior.Code.matrix
    (d,((n,p.1.2),Keep.prices d,Keep.removed z.2.1,regions (d,s)))

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encList encPair encNat encRat encBool
  normalize Prim.cities Keep.prices Keep.removed regions Exterior.Code.singleTours Exterior.Code.matrix

theorem singleBranch_poly : ComputableInPolyTime singleBranch Paper.batchEncoding toursEncoding := by
  have z := (snd suppliedEncoding (encPair recordEnc agendaEnc)).fst'.fst'
  have a := z.fst'.snd'.snd'
  have d := a.fst'
  have n := unary_sub' (Prim.cities_poly.comp (normalize_poly.comp d)) (const 1)
  have x := (fst suppliedEncoding (encPair recordEnc agendaEnc)).snd'
  have k := Keep.removed_poly.comp z.snd'.fst'
  have b := Flex.shift_clusters_poly.comp (d.prod a.snd'.snd')
  have raw := (n.prod x).prod ((Keep.prices_poly.comp d).prod (k.prod b))
  exact (Exterior.Code.singleTours_time Exterior.Code.matrix_time).comp (d.prod raw)
end

variable {n : ℕ} {c : Reservations.Prices (n+1)} {xs : List ℚ} {z : ℚ}
  {d : Bands (realCost (ShiftMachine.divided c z)) (edgeVec (n+1) xs)}
  {hx : IsHeldKarpFeasible (edgeVec (n+1) xs)}
  {L : d.Schedules (Near.feasible_gap hx)} {T : Finset (Label (n+1))} {W : Realized L T}
local notation "p₀" => (input c,xs)
local notation "m₀" => Paper.batch p₀
local notation "a₀" => ShiftMachine.constructForest p₀
local notation "q₀" => ShiftMachine.divided c z

attribute [local irreducible] ShiftMachine.constructForest Exterior.Code.singleTours
  Exterior.Code.matrix Keep.prices Keep.removed regions

theorem singleBranch_bound (hn : 2 ≤ n) (hq : Reservations.Metric q₀)
    (hout : a₀.1.2.2.1 = input q₀) (hs : (a₀.1.2.2.2.2:ℝ) = d.u)
    (v : ShiftMachine.Built d hx a₀.2)
    (replay : Execution.mk L T W = Execution.mk v.P v.T v.Q)
    (unit : TSPGap.lpCost (realCost q₀) (edgeVec (n+1) xs) = 1)
    (floor : Floor singleBranch c xs z) :
    ∃ find, (∀ μ : TSPGap.TreeDist n (internal (edgeVec (n+1) xs)), Detects hn μ find) ∧
      ∃ T₁ i j, L.singleExit T₁ i j ≤ splitMean (Near.feasible_gap hx)
        (fitted hn find) L.singleExit ∧ uniform ≤ L.singleExit T₁ i j := by
  have eq : L = v.P := congrArg Execution.schedule replay
  have rem (U) : (∃ D ∈ Keep.removed a₀.2.1, SmallCut.members (n+1) D = U) ↔ U ∈ L.removals := by
    simp only [eq,SmallCut.members_decode,Keep.removed_iff v.records]
  refine ⟨_,Exterior.Code.search_valid Exterior.Code.matrix_counts hn xs,
    Exterior.Code.selected_single Exterior.Code.matrix_counts hn hq (Keep.prices_correct hq)
      rfl unit (Flex.shift_clusters hq hs) rem ?_⟩
  simp only [Floor,singleBranch,Paper.batch,Paper.stages,Paper.run,hout,
    normalize_input,Prim.cities_correct,Nat.add_sub_cancel] at floor
  exact floor

theorem entropy_for_branches (hn : 2 ≤ n) (hx : IsHeldKarpFeasible (edgeVec (n+1) xs)) :
    ∃ μ : TSPGap.TreeDist n (internal (edgeVec (n+1) xs)), TSPGap.IsMaxEntropyLimit μ := by
  obtain ⟨μ,h,_⟩ := exterior_events hn (Near.feasible_gap hx)
  exact ⟨μ,h⟩

end Reservations.Paper.Spread
#print axioms Reservations.Paper.Spread.singleBranch_poly
#print axioms Reservations.Paper.Spread.singleBranch_bound
#print axioms Reservations.Paper.Spread.entropy_for_branches
