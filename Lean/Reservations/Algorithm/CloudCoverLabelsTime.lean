import CloudCoverSolo
import CloudCoverRetainedTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Lookup of designated labels and extraction of the remaining
physical edge occurrences. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut
set_option maxHeartbeats 1850000
set_option maxRecDepth 8250

abbrev tokenEnc := encPair receiptEnc encBool
abbrev testTokenEnc := encPair (encList pairEnc) tokenEnc

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList

theorem primaryLabel_time :
    ComputableInPolyTime (fun q : Display × ℕ => primaryLabel q.1 q.2)
      (encPair ledgerEnc encNat) encNat := by
  have a := fst ledgerEnc encNat
  have i := snd ledgerEnc encNat
  have sel := beq (snd encNat pairEnc).fst' (fst encNat pairEnc)
  have addr := (listGetDWithInput (filterWith sel i a.fst') (const 0) (0,0)).snd'
  have val := beq (snd pairEnc receiptEnc).fst' (fst pairEnc receiptEnc)
  have hs := filterWith val (addr.prod (const 0)) a.snd'
  exact (listGetDWithInput hs (const 0) ((0,0),0,0)).snd'.fst'

theorem tokenLabel_time : ComputableInPolyTime tokenLabel tokenEnc encNat :=
  let p := fst receiptEnc encBool
  ComputableInPolyTime.ite (snd receiptEnc encBool) p.snd'.snd' p.snd'.fst'

theorem chosenSlot_time :
    ComputableInPolyTime (fun q : List Pair × Token => chosenSlot q.1 q.2)
      testTokenEnc encBool := by
  have a := fst (encList pairEnc) tokenEnc
  have b := snd (encList pairEnc) tokenEnc
  have test := beq (snd encNat pairEnc).snd' (fst encNat pairEnc)
  have yes := anyWith test b.fst'.fst'.fst' a
  exact bool_and' (bool_and' (bool_not.comp b.snd') (beq b.fst'.fst'.snd' (const 0))) yes

theorem isSolo_time :
    ComputableInPolyTime (fun q : List Pair × Token => isSolo q.1 q.2)
      testTokenEnc encBool := by
  have lbl := tokenLabel_time.comp (snd (encList pairEnc) tokenEnc)
  exact bool_and' (bool_not.comp (beq lbl (const 0))) (bool_not.comp chosenSlot_time)

theorem solo_time : ComputableInPolyTime solo ledgerEnc (encList tokenEnc) := by
  have row := mapWith (id' (encIn:=tokenEnc)) (snd (encList encBool) receiptEnc)
    (fst (encList encBool) receiptEnc)
  have both := flatMapWith row (const [false,true]) (snd (encList pairEnc) (encList receiptEnc))
  exact filterWith isSolo_time (fst (encList pairEnc) (encList receiptEnc)) both

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.primaryLabel_time
#print axioms Reservations.Paper.DirectedLP.solo_time
