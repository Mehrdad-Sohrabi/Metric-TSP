import CloudBlockStreamTime
import CloudExteriorDecode
import CloudExteriorRoots
import CloudJointSourceTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! All zero-price links are included exactly once. -/
namespace Reservations.Paper.Basis
open Finset TSPGap MetricTSP Paper.Cable Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

def unpaid (p : ℕ × List ℚ) (e : Flex.Index) :=
  decide (edgeEntry p.1 p.2 e.1 e.2 = 0)

def freebies (p : ℕ × List ℚ) := (edgePairs p.1).filter (unpaid p)

theorem freebies_spec (n : ℕ) (cs : List ℚ) :
    Copies (Bands.freeKit (edgeVec (n+1) cs)).1 (freebies (n+1,cs)) := by
  classical
  let z := (order (n+1)).filter (fun e => unpaid (n+1,cs) (code e))
  have ok (e : Label (n+1)) :
      unpaid (n+1,cs) (code e) = true ↔ edgeVec (n+1) cs e = 0 := by
    change decide (entry n cs (code e) = 0) = true ↔ _
    rw [decide_eq_true_eq,← entry_real]
    norm_cast
  have all : z.toFinset = (edgeFinset (n+1)).filter (fun e => edgeVec (n+1) cs e = 0) := by
    ext e
    simp only [z,List.mem_toFinset,List.mem_filter,in_order,ok,mem_filter]
  have nd : z.Nodup := by
    have h : ((order (n+1)).map Exterior.Code.code).Nodup := (code_order _).symm ▸ nodup_edgePairs _
    exact h.of_map.filter _
  apply Ordered.copies
  refine ⟨z,?_,?_⟩
  · rw [Bands.freeKit,←all,List.toFinset_val,List.dedup_eq_self.mpr nd]
  change z.map Exterior.Code.code = (edgePairs (n+1)).filter (unpaid (n+1,cs))
  rw [←code_order,List.filter_map]
  rfl

abbrev valueCode := encPair encUnary SmallCut.ratListEnc

section
attribute [local irreducible] encList encPair encUnary encNat encRat edgeEntry edgePairs

theorem unpaid_time :
    ComputableInPolyTime (fun p : (ℕ × List ℚ) × Flex.Index => unpaid p.1 p.2)
      (encPair valueCode positionCode) encBool := by
  have v := fst valueCode positionCode
  have e := snd valueCode positionCode
  exact decide_eq' (SmallCut.edge_poly v.fst' v.snd' e.fst' e.snd') (const 0)

theorem freebies_time : ComputableInPolyTime freebies valueCode linksCode := by
  have rows := filterWith unpaid_time id' (SmallCut.pairs_poly.comp (fst encUnary SmallCut.ratListEnc))
  have both := (unary_to_binary.comp (fst encUnary encUnary)).prod (unary_to_binary.comp (snd encUnary encUnary))
  have conv : ComputableInPolyTime (id : Flex.Index → Flex.Index) positionCode indexCode := both
  have time := (ComputableInPolyTime.map conv).comp rows
  simp only [Function.comp_def,List.map_id_fun,id_eq] at time
  exact time

end
end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.freebies_spec
#print axioms Reservations.Paper.Basis.freebies_time
