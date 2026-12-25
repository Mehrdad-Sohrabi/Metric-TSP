import CloudCoverCompressionStep
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial time for selecting the minimum mass-to-direction ratio
and making one exact integral elimination. -/
namespace Reservations.Paper.Fair.Search.Reduce
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP
set_option maxHeartbeats 500000
set_option maxRecDepth 9200

abbrev tableEnc := encList taggedSeedEnc
abbrev pivotEnc := encPair tableEnc linksCode
abbrev termEnc := encPair pivotEnc encUnary

section
attribute [local irreducible] encUnary encBool encList encPair encNat

theorem valid_poly :
    ComputableInPolyTime (fun p : ℕ × Table => valid p.1 p.2) compressionEnc encBool := by
  have n := fst encUnary tableEnc
  have r := (snd encUnary taggedSeedEnc).snd'
  have a := (length_list encBool).comp r
  exact allWith (beq a (fst encUnary taggedSeedEnc)) n (snd encUnary tableEnc)

theorem cell_poly :
    ComputableInPolyTime (fun p : Pivot × ℕ => cell p.1 p.2) termEnc taggedSeedEnc :=
  listGetDWithInput (fst pivotEnc encUnary).fst' (snd pivotEnc encUnary) default

theorem wt_poly :
    ComputableInPolyTime (fun p : Pivot × ℕ => wt p.1 p.2) termEnc encNat := cell_poly.fst'.snd'

theorem coef_poly :
    ComputableInPolyTime (fun p : Pivot × ℕ => coef p.1 p.2) termEnc pairEnc :=
  listGetDWithInput (fst pivotEnc encUnary).snd' (snd pivotEnc encUnary) (0,0)

theorem pos_poly :
    ComputableInPolyTime (fun p : Pivot × ℕ => pos p.1 p.2) termEnc encNat :=
  binary_sub' coef_poly.fst' coef_poly.snd'

attribute [local irreducible] wt coef pos cell

theorem wins_poly :
    ComputableInPolyTime (fun p : Pivot × ℕ => wins p.1 p.2) termEnc encBool := by
  have q := fst pivotEnc encUnary
  have m := (length_list taggedSeedEnc).comp q.fst'
  have i := fst termEnc encUnary
  have j := i.fst'.prod (snd termEnc encUnary)
  have test := binary_le' (binary_mul' (wt_poly.comp i) (pos_poly.comp j))
    (binary_mul' (wt_poly.comp j) (pos_poly.comp i))
  exact bool_and' (binary_lt' (const 0) pos_poly) (allWith test id' (range.comp m))

theorem best_poly : ComputableInPolyTime best pivotEnc encUnary := by
  have n := (length_list taggedSeedEnc).comp (fst tableEnc linksCode)
  exact listHeadDWithInput (filterWith wins_poly id' (range.comp n)) (const 0)

theorem revised_poly :
    ComputableInPolyTime (fun p : (Pivot × ℕ) × ℕ => revised p.1.1 p.1.2 p.2)
      (encPair termEnc encUnary) encNat := by
  have k := fst termEnc encUnary
  have i := k.fst'.prod (snd termEnc encUnary)
  have a := wt_poly.comp i
  have b := wt_poly.comp k
  have c := coef_poly.comp k
  have e := coef_poly.comp i
  exact binary_sub' (binary_add' (binary_mul' a c.fst') (binary_mul' b e.snd'))
    (binary_add' (binary_mul' a c.snd') (binary_mul' b e.fst'))

attribute [local irreducible] revised best wins

theorem replace_poly :
    ComputableInPolyTime (fun p : (Pivot × ℕ) × ℕ => replace p.1.1 p.1.2 p.2)
      (encPair termEnc encUnary) taggedSeedEnc := by
  have c := cell_poly.comp ((fst termEnc encUnary).fst'.prod (snd termEnc encUnary))
  exact (c.fst'.fst'.prod revised_poly).prod c.snd'

theorem reduce_poly : ComputableInPolyTime reduce pivotEnc tableEnc := by
  have n := (length_list taggedSeedEnc).comp (fst tableEnc linksCode)
  have L := mapWith replace_poly ((id' (encIn:=pivotEnc)).prod best_poly) (range.comp n)
  have a := (id' (encIn:=taggedSeedEnc)).fst'.snd'
  exact (ComputableInPolyTime.filter (bool_not.comp (beq a (const 0)))).comp L

attribute [local irreducible] reduce valid

theorem step_poly {d : Direction} (hd : DirectionPoly d) :
    ComputableInPolyTime (fun p : ℕ × Table => step d p.1 p.2) compressionEnc (encList taggedSeedEnc) := by
  have n := fst encUnary tableEnc
  have L := snd encUnary tableEnc
  have tags := (ComputableInPolyTime.map (id' (encIn:=taggedSeedEnc)).snd').comp L
  have le := unary_lt' (unary_add' n (const 1)) ((length_list taggedSeedEnc).comp L)
  unfold DirectionPoly at hd
  have q := L.prod (hd.comp (n.prod tags))
  exact ComputableInPolyTime.ite valid_poly (ite_decide le (reduce_poly.comp q) L) (const [])
end
end Reservations.Paper.Fair.Search.Reduce
#print axioms Reservations.Paper.Fair.Search.Reduce.step_poly
