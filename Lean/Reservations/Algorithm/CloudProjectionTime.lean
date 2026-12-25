import CloudProjectionEliminate
import CloudSecondDivisionTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary running time of the bridge oracle's elimination routine

The pool of keys is fixed before the first step. Unchanged rows copy their
input, and every replacement is a sublist of this fixed pool. A length
guard also bounds a step on arbitrary intermediate data.
-/
namespace Reservations.Paper.Fair.Search.Affine
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option quotPrecheck false

abbrev keyEnc := encPair encNat nodeCode
abbrev equationEnc := encList keyEnc
abbrev tableEnc := encList equationEnc
abbrev frameEnc := encPair equationEnc equationEnc
abbrev adjustEnc := encPair frameEnc keyEnc

section
attribute [local irreducible] encBool encList encPair encUnary encNat

theorem allKeys_poly : ComputableInPolyTime allKeys tableEnc equationEnc := by
  exact flatMapWith (snd encBool equationEnc) (const true) id'

theorem free_poly : ComputableInPolyTime free tableEnc equationEnc := by
  have eq := beq (snd encBool keyEnc) (const one)
  exact filterWith (bool_not.comp eq) (const true) allKeys_poly

theorem cross_poly :
    ComputableInPolyTime (fun p : (EqRow × EqRow) × EqRow => cross p.1.1 p.1.2 p.2)
      (encPair frameEnc equationEnc) equationEnc := by
  have p := fst frameEnc equationEnc
  have v := fst frameEnc keyEnc
  have x := snd frameEnc keyEnc
  have hit := bool_xor.comp ((contains v.fst' x).prod (contains v.snd' x))
  exact filterWith hit (p.snd'.prod (snd frameEnc equationEnc)) p.fst'

theorem pivotRow_poly :
    ComputableInPolyTime (fun p : Table × Key => pivotRow p.1 p.2)
      (encPair tableEnc keyEnc) equationEnc := by
  have yes := contains (snd keyEnc equationEnc) (fst keyEnc equationEnc)
  exact listHeadDWithInput (filterWith yes (snd tableEnc keyEnc) (fst tableEnc keyEnc)) (const [])

attribute [local irreducible] cross pivotRow allKeys
theorem adjust_poly :
    ComputableInPolyTime (fun p : ((EqRow × EqRow) × Key) × EqRow =>
      adjust p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair adjustEnc equationEnc) equationEnc := by
  have p := fst adjustEnc equationEnc
  have r := snd adjustEnc equationEnc
  exact ComputableInPolyTime.ite (contains r p.snd')
    (cross_poly.comp ((p.fst'.fst'.prod r).prod p.fst'.snd')) r

theorem step_poly : ComputableInPolyTime (fun p : (Table × Table) × Key =>
    step p.1.1 p.1.2 p.2) (encPair (encPair tableEnc tableEnc) keyEnc) tableEnc := by
  have p := fst (encPair tableEnc tableEnc) keyEnc
  have k := snd (encPair tableEnc tableEnc) keyEnc
  have c := unary_le' ((length_list equationEnc).comp p.snd')
    ((length_list equationEnc).comp p.fst')
  have pivot := pivotRow_poly.comp (p.snd'.prod k)
  have calcRows := mapWith adjust_poly (((allKeys_poly.comp p.fst').prod pivot).prod k) p.snd'
  exact ite_decide c calcRows (const [])
end

theorem size_bound (base t : Table) (k : Key) (u v : EqRow) (h : t.length ≤ base.length) :
    (tableEnc (t.map (adjust u v k))).length ≤
    (tableEnc t).length + (tableEnc (base.map (fun _ => u))).length := by
  induction t generalizing base with
  | nil => simp [tableEnc,encList_nil]
  | cons a t ih =>
    cases base with
    | nil => simp at h
    | cons b B =>
      have smaller := ih B (by simpa using h)
      have cap : (equationEnc (adjust u v k a)).length ≤
          (equationEnc a).length + (equationEnc u).length := by
        unfold adjust
        split
        · exact (length_encList_sublist keyEnc List.filter_sublist).trans (Nat.le_add_left _ _)
        exact Nat.le_add_right _ _
      simp only [tableEnc,List.map_cons,encList_cons,List.length_append,length_frame] at smaller ⊢
      omega

section
attribute [local irreducible] encBool encList encPair encUnary encNat
theorem feasible_poly : ComputableInPolyTime feasible tableEnc encBool := by
  have bank := mapWith (fst equationEnc equationEnc) allKeys_poly (id' (encIn:=tableEnc))
  have run : ComputableInPolyTime (fun t => (free t).foldl (step t) t) tableEnc tableEnc := by
    refine foldlWith_of_bounded_growth (step:=step) id' free_poly id' step_poly
      bank.polyBounded_length ?_
    intro t state k _
    simp only [step]
    split
    next h => exact size_bound t state k _ _ h
    simp [tableEnc,encList_nil]
  exact allWith (bool_not.comp (contains (snd encBool equationEnc) (const one))) (const true) run
end
end Reservations.Paper.Fair.Search.Affine
#print axioms Reservations.Paper.Fair.Search.Affine.feasible_poly
