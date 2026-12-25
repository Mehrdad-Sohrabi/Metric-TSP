import CloudSoftTable
import CloudSoftSolveTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial running time of the interval table

The table stores at most one sublist of the input states per ordered
state pair. Its encoding is bounded by the table of full lists, even
if all records are malformed. -/
namespace Reservations.Paper.Polygon
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1550000
set_option maxRecDepth 8900
attribute [local irreducible] encUnary encRat encList encPair encBool encNat update

theorem keys_time : ComputableInPolyTime keys choiceCode (encList keyCode) := by
  have p := fst choiceCode stateCode
  have q := snd choiceCode stateCode
  exact flatMapWith (mapWith (id' (encIn:=keyCode)) q p) id' id'

attribute [local irreducible] keys
theorem refresh_time :
    ComputableInPolyTime (fun p : Engine × Table => refresh p.1.2.1 p.1.2.2 p.2)
      (encPair engineCode tableCode) tableCode := by
  let code := encPair engineCode tableCode
  have j := fst code keyCode
  have k := snd code keyCode
  have row := k.prod (update_time j.fst'.snd'.fst' j.fst'.snd'.snd' j.snd' k)
  exact mapWith row id' (keys_time.comp (fst engineCode tableCode).snd'.fst')

theorem bounded (K : List Key) (A : Choice) (E : Scores) (T : Table) :
    (tableCode (K.map fun k => (k,update A E T k))).length ≤
    (tableCode (K.map fun k => (k,A))).length := by
  induction K with
  | nil => exact le_rfl
  | cons k K ih =>
    have le : (choiceCode (update A E T k)).length ≤ (choiceCode A).length := by
      rw [update]
      exact length_encList_sublist stateCode List.filter_sublist
    simp only [tableCode,rowCode,List.map_cons,encList_cons,List.length_append,
      length_frame,length_encPair] at ih ⊢
    omega

theorem table_time : ComputableInPolyTime
    (fun p : Engine => table p.2.1 p.2.2 (p.1+1)) engineCode tableCode := by
  have data := id' (encIn:=engineCode)
  have A := data.snd'.fst'
  have full := mapWith ((snd choiceCode keyCode).prod (fst choiceCode keyCode)) A (keys_time.comp A)
  refine iterateWithInput_of_bounded_growth (step:=fun g : Engine => refresh g.2.1 g.2.2)
    (unary_add' data.fst' (const 1)) (const []) refresh_time ⟨full.polyBounded_length,?_⟩
  intro p T
  exact (bounded (keys p.2.1) p.2.1 p.2.2 T).trans (Nat.le_add_left _ _)

theorem solve_time : ComputableInPolyTime solve engineCode choiceCode := by
  have bound := unary_add' (id' (encIn:=engineCode)).fst' (const 1)
  exact read_time table_time ((const (0,0)).prod (bound.prod (const 0)))

end Reservations.Paper.Polygon
#print axioms Reservations.Paper.Polygon.solve_time
