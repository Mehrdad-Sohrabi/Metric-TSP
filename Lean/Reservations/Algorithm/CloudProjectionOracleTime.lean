import CloudProjectionSystem
import CloudSecondWitnessTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Running time for the coordinate equations and the complete bridge test -/
namespace Reservations.Paper.Fair.Search.Affine
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2300000
set_option maxRecDepth 12500
abbrev paramEnc := encPair nodeCode (encPair nodeCode encNat)
section
attribute [local irreducible] encBool encList encPair encUnary encNat
variable {α : Type} {src : α ↪ List Bool} {w b : α → ℕ} {c d m x : α → Bits}
    {lo : α → Rows} {s : α → EqRow} {k : α → Key} {test : α → Bool}

theorem addIf_time (ht : ComputableInPolyTime test src encBool)
    (hk : ComputableInPolyTime k src keyEnc) (hs : ComputableInPolyTime s src equationEnc) :
    ComputableInPolyTime (fun z => addIf (test z) (k z) (s z)) src equationEnc :=
  ComputableInPolyTime.ite ht ((cons keyEnc).comp (hk.prod hs)) hs

theorem entry_poly : ComputableInPolyTime (fun p : ℕ × ℕ => entry p.1 p.2)
    (encPair encNat encNat) keyEnc := by
  have i := fst encNat encNat
  have k := snd encNat encNat
  exact (const 1).prod ((cons encNat).comp (i.prod ((cons encNat).comp (k.prod (const [])))))

theorem rowEq_poly :
    ComputableInPolyTime (fun p : (Bits × Bits × ℕ) × ℕ =>
      rowEq p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair paramEnc encNat) equationEnc := by
  have p := fst paramEnc encNat
  have i := snd paramEnc encNat
  have b := p.snd'.snd'
  have x := p.snd'.fst'
  have yes := bool_and' (contains x i) (bool_not.comp (beq b (const 0)))
  have index := ComputableInPolyTime.ite (beq b (const 1))
    (const (encOut:=keyEnc) one) ((const 2).prod x)
  have localRows := addIf_time yes index (mapWith entry_poly i x)
  exact addIf_time (contains p.fst' i) ((binary_add' (const 3) b).prod x) localRows

attribute [local irreducible] rowEq feasible
theorem block_time (hw : ComputableInPolyTime w src encUnary)
    (hc : ComputableInPolyTime c src nodeCode) (hx : ComputableInPolyTime x src nodeCode)
    (hb : ComputableInPolyTime b src encNat) :
    ComputableInPolyTime (fun z => block (w z) (c z) (x z) (b z)) src tableEnc :=
  mapWith rowEq_poly (hc.prod (hx.prod hb)) (binary_range.comp hw)

attribute [local irreducible] block
theorem oracle_time (hw : ComputableInPolyTime w src encUnary)
    (hc : ComputableInPolyTime c src nodeCode) (hd : ComputableInPolyTime d src nodeCode)
    (hm : ComputableInPolyTime m src nodeCode) (hl : ComputableInPolyTime lo src nodesCode) :
    ComputableInPolyTime (fun z => oracle (w z) (c z) (d z) (m z) (lo z)) src encBool := by
  have p := fst (encPair encUnary nodeCode) nodeCode
  have v := snd (encPair encUnary nodeCode) nodeCode
  have tail := flatMapWith (block_time p.fst' p.snd' v (const 2)) (hw.prod hc) hl
  have both := (listAppend equationEnc).comp
    ((block_time hw hc hm (const 0)).prod (block_time hw hc hd (const 1)))
  exact feasible_poly.comp ((listAppend equationEnc).comp (both.prod tail))
end
end Reservations.Paper.Fair.Search.Affine
#print axioms Reservations.Paper.Fair.Search.Affine.oracle_time
