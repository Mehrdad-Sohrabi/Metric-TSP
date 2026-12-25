import CloudFlexCashParts
import CloudFlexCashRuleTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Runtime of the incident-marker and replacement searches -/
namespace Reservations.Paper.Basis.ScanPrice.Cash
open Flex Flex.Measure Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1950000
set_option maxRecDepth 10500

abbrev linkCode := encPair encUnary sidesCode
abbrev lookupCode := encPair (encPair encUnary (encList rowEnc)) sidesCode
abbrev purchaseCode := encPair tenderCode sidesCode
abbrev boughtCode := encPair indexCode encRat

section
attribute [local irreducible] encList encPair encRat encNat encBool encUnary equalCity
attribute [local irreducible] baseFee premiumFee winner

theorem away_poly :
    ComputableInPolyTime (fun p : (ℕ × Cell) × Row => away p.1.1 p.1.2 p.2)
      (encPair inclusionCode rowEnc) encBool := by
  have a := fst inclusionCode rowEnc
  have b := (snd inclusionCode rowEnc).fst'.fst'
  exact bool_not.comp (bool_or' (equalCity_poly.comp (a.prod b.fst'))
    (equalCity_poly.comp (a.prod b.snd')))

attribute [local irreducible] away

theorem joint_poly :
    ComputableInPolyTime (fun p : (ℕ × Arc) × Row => joint p.1.1 p.1.2 p.2)
      (encPair linkCode rowEnc) encBool := by
  have r := snd linkCode rowEnc
  have a := fst linkCode rowEnc
  have u := away_poly.comp ((a.fst'.prod a.snd'.fst').prod r)
  have v := away_poly.comp ((a.fst'.prod a.snd'.snd').prod r)
  exact bool_and' (bool_not.comp u) (bool_not.comp v)

theorem backup_poly :
    ComputableInPolyTime (fun p : (ℕ × List Row) × Arc => backup p.1.1 p.1.2 p.2)
      lookupCode indexCode := by
  let m := encPair encUnary (encList rowEnc)
  have a := fst m sidesCode
  have g := filterWith joint_poly (a.fst'.prod (snd m sidesCode)) a.snd'
  have b := (listGetD_binary (encA:=rowEnc) default g (const 0)).fst'.snd'
  exact (unary_to_binary.comp b.fst').prod (unary_to_binary.comp b.snd')

theorem replaceFee_poly :
    ComputableInPolyTime (fun p : Tender × Index => replaceFee p.1 p.2) costCode encRat :=
  rat_add' baseFee_poly premiumFee_poly

attribute [local irreducible] replaceFee

theorem purchase_poly :
    ComputableInPolyTime (fun p : Tender × Arc => purchase p.1 p.2)
      purchaseCode boughtCode := by
  have z := fst tenderCode sidesCode
  have item := z.fst'.fst'.fst'.prod (snd tenderCode sidesCode)
  have cost := replaceFee_poly.comp
    ((fst purchaseCode positionCode).fst'.prod (snd purchaseCode positionCode))
  have a := winner_poly (f:=fun p : Tender × Arc => replaceFee p.1) item cost
  have b := (unary_to_binary.comp a.fst').prod (unary_to_binary.comp a.snd')
  exact b.prod (replaceFee_poly.comp (z.prod a))

end
end Reservations.Paper.Basis.ScanPrice.Cash
#print axioms Reservations.Paper.Basis.ScanPrice.Cash.purchase_poly

