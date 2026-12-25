import CloudThirdPrice
import CloudThirdPlayTime
import CloudThirdCodeCollapseTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time for the full rational third-pass estimator

The counter is unary for the scan of preceding coordinates. Every mask
and every subspace test uses its binary representation on the same book.
-/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2400000
set_option maxRecDepth 12500

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair
  xorBits markWord slotWord nonslotCode eval inSpan upperCode indicatorCode collapseCode
  hintCode biasCode clearRun clearPolicy settled
variable {α : Type} {src : α ↪ List Bool} {p : α → Book} {k : α → ℕ}
    {v d a : α → Bits} {w : α → ℚ} {o : α → Owner} {ad : α → AdviceCode}
    (hp : ComputableInPolyTime p src bookEnc) (hk : ComputableInPolyTime k src encUnary)
    (hv : ComputableInPolyTime v src nodeCode) (hd : ComputableInPolyTime d src nodeCode)
    (ha : ComputableInPolyTime a src nodeCode) (hw : ComputableInPolyTime w src encRat)
    (ho : ComputableInPolyTime o src ownEnc) (had : ComputableInPolyTime ad src adviceCodeEnc)

include hp hk hv ha hw in
theorem itemCode_time :
    ComputableInPolyTime (fun x => itemCode (p x) (k x) (v x) (a x) (w x)) src encRat := by
  have up := upperCode_time 40 hp (unary_to_binary.comp hk) hv ha (rat_sub' (const 0) hw)
  exact rat_div' (rat_sub' up (rat_mul' (const 7) hw)) (const 12)

include hw in
theorem positivePart_time :
    ComputableInPolyTime (fun x => positivePart (w x)) src encRat :=
  ComputableInPolyTime.ite (rat_lt' hw (const 0)) (const 0) hw

include hp hv ha in
theorem missedCode_time :
    ComputableInPolyTime (fun x => missedCode (p x).1.1 (v x) (a x)) src encRat :=
  ComputableInPolyTime.ite (eval_poly.comp ((hp.fst'.fst'.prod hv).prod ha)) (const 0) (const 1)

include hp hk hv hd ha in
theorem paidCode_time :
    ComputableInPolyTime (fun x => paidCode (p x) (k x) (v x) (d x) (a x)) src encRat :=
  ComputableInPolyTime.ite (inSpan_time hp (unary_to_binary.comp hk) hv hd ha) (const 1) (const 0)

attribute [local irreducible] itemCode positivePart missedCode paidCode

include hp hk hv hd ha in
theorem costCode_time :
    ComputableInPolyTime (fun x => costCode (p x) (k x) (v x) (d x) (a x)) src encRat :=
  rat_mul' (missedCode_time hp hv ha) (paidCode_time hp hk hv hd ha)

include hp ho in
theorem chargeCode_time :
    ComputableInPolyTime (fun x => chargeCode (p x) (o x)) src encRat := by
  have amount := rat_add' (positivePart_time ho.snd'.fst'.snd'.snd')
    (positivePart_time ho.snd'.snd'.snd'.snd')
  exact rat_div' (rat_mul' (rat_sub' (const 1) (biasCode_time hp ho)) amount) (const 4)

attribute [local irreducible] costCode chargeCode

include hp hk hv hd ho in
theorem actualCode_time :
    ComputableInPolyTime (fun x => actualCode (p x) (k x) (v x) (d x) (o x)) src encRat := by
  have mark := markWord_poly.comp (hp.fst'.fst'.prod ho)
  have left := costCode_time hp hk hv hd (slotWord_time ho (const true))
  have right := costCode_time hp hk hv hd (slotWord_time ho (const false))
  exact rat_add' (rat_add' (rat_mul' ho.fst'.snd' (costCode_time hp hk hv hd mark))
    (rat_mul' (positivePart_time ho.snd'.fst'.snd'.snd') left))
    (rat_mul' (positivePart_time ho.snd'.snd'.snd'.snd') right)

include hp hk hv hd ho in
theorem clearCode_time :
    ComputableInPolyTime (fun x => clearCode (p x) (k x) (v x) (d x) (o x)) src encRat := by
  have mark := markWord_poly.comp (hp.fst'.fst'.prod ho)
  have check := inSpan_time hp (unary_to_binary.comp hk) hv hd mark
  have run := clearRun_poly.comp (((hp.prod hv).prod hd).prod hk)
  have ok := clearPolicy_poly.comp (((hp.prod run).prod ho).prod (const false))
  exact ComputableInPolyTime.ite (bool_and' (bool_not.comp check) ok) (const 1) (const 0)

attribute [local irreducible] actualCode clearCode

include hp hk hv hd ho in
theorem middleCode_time :
    ComputableInPolyTime (fun x => middleCode (p x) (k x) (v x) (d x) (o x)) src encRat := by
  have mark := markWord_poly.comp (hp.fst'.fst'.prod ho)
  have a := rat_mul' ho.fst'.snd' (paidCode_time hp hk hv hd mark)
  have b := rat_mul' (chargeCode_time hp ho) (clearCode_time hp hk hv hd ho)
  exact rat_mul' (missedCode_time hp hv mark) (rat_add' a b)

include had in
theorem factorCode_time :
    ComputableInPolyTime (fun x => factorCode (ad x)) src encRat :=
  ComputableInPolyTime.ite had.fst' (const (11/10)) (const 1)

include hp hk hv hd had in
theorem rebateCode_time :
    ComputableInPolyTime (fun x => rebateCode (p x) (k x) (v x) (d x) (ad x)) src encRat := by
  have mark := markWord_poly.comp (hp.fst'.fst'.prod had.snd'.fst')
  have on := bool_and' had.fst' (settled_time (unary_to_binary.comp hk) mark)
  have a := rat_mul' (const (748896/10000000+251104/1000000)) (missedCode_time hp hv mark)
  have slot := slotWord_time had.snd'.snd'.fst' had.snd'.snd'.snd'
  have b := rat_mul' (rat_sub' a (const (251104/1000000))) (paidCode_time hp hk hv hd slot)
  exact ComputableInPolyTime.ite on b (const 0)

attribute [local irreducible] middleCode factorCode rebateCode

include hp hk hv hd ho in
theorem earlyCode_time :
    ComputableInPolyTime (fun x => earlyCode (p x) (k x) (v x) (d x) (o x)) src encRat := by
  have charge := chargeCode_time hp ho
  have hint := hintCode_time hp ho
  have bits := unary_to_binary.comp hk
  have js := (cons ownEnc).comp (ho.prod (const []))
  have a := rat_mul' charge (indicatorCode_time 1 hp bits hv js)
  have rate := rat_mul' (rat_mul' (const 2) (factorCode_time hint)) charge
  have diff := positivePart_time (rat_sub' ho.fst'.snd' rate)
  have mark := markWord_poly.comp (hp.fst'.fst'.prod ho)
  have b := rat_mul' diff (collapseCode_time 3 1 hp bits hv hd js mark)
  exact rat_add' (rat_add' a b) (rat_mul' charge (rebateCode_time hp hk hv hd hint))

attribute [local irreducible] earlyCode

include hp hk hv hd ho in
theorem jointCode_time :
    ComputableInPolyTime (fun x => jointCode (p x) (k x) (v x) (d x) (o x)) src encRat := by
  have bits := unary_to_binary.comp hk
  have slot := settled_time bits (slotWord_time ho (const true))
  have mark := settled_time bits (markWord_poly.comp (hp.fst'.fst'.prod ho))
  exact ComputableInPolyTime.ite slot (actualCode_time hp hk hv hd ho)
    (ComputableInPolyTime.ite mark (middleCode_time hp hk hv hd ho) (earlyCode_time hp hk hv hd ho))

attribute [local irreducible] jointCode

theorem ownerCode_poly :
    ComputableInPolyTime (fun t : ((Book × ℕ) × Record) × Owner =>
      ownerCode t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2) (encPair raterEnc ownEnc) encRat := by
  have y := fst raterEnc ownEnc
  have o := snd raterEnc ownEnc
  have p := y.fst'.fst'
  have k := y.fst'.snd'
  have v := y.snd'.fst'
  have mark := markWord_poly.comp (p.fst'.fst'.prod o)
  have a := itemCode_time p k v mark o.fst'.snd'
  have b := itemCode_time p k v (slotWord_time o (const true)) o.snd'.fst'.snd'.snd'
  have c := itemCode_time p k v (slotWord_time o (const false)) o.snd'.snd'.snd'.snd'
  exact rat_add' (rat_add' (rat_add' a b) c)
    (rat_mul' (const (2/3)) (jointCode_time p k v y.snd'.snd' o))

theorem looseCode_poly :
    ComputableInPolyTime (fun t : ((Book × ℕ) × Record) × Row =>
      looseCode t.1.1.1 t.1.1.2 t.1.2.1 t.2) (encPair raterEnc rowEnc) encRat := by
  have y := fst raterEnc rowEnc
  have i := snd raterEnc rowEnc
  have on := nonslotCode_time y.fst'.fst' i.snd'.fst'
  exact itemCode_time y.fst'.fst' y.fst'.snd' y.snd'.fst' i.snd'.fst'
    (ComputableInPolyTime.ite on i.snd'.snd' (const 0))

attribute [local irreducible] ownerCode looseCode

theorem rateThird_poly : RateTime rateThird := by
  have t := id' (encIn:=raterEnc)
  have rows := t.fst'.fst'.snd'.fst'
  exact rat_add' (rationalSum_poly.comp (mapWith looseCode_poly t rows.fst'))
    (rationalSum_poly.comp (mapWith ownerCode_poly t rows.snd'))

theorem thirdTrials_poly {solve : JoinSolver} (hs : ComputableInPolyTime solve simpleEnc linksCode) :
    ComputableInPolyTime (thirdTrials solve) bookEnc nodesCode :=
  runWith_poly rateThird_poly hs

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.rateThird_poly
#print axioms Reservations.Paper.Fair.Search.thirdTrials_poly
