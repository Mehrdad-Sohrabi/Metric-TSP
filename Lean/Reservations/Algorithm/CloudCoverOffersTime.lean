import CloudCoverOffers
import CloudCoverSlotsTime
import CloudKeepEdgeTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial runtime of assigning column addresses, generating
all matching tickets and extracting the physical price vector. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut Flex
set_option maxHeartbeats 1500000
set_option maxRecDepth 7900

abbrev headerEnc := encPair encNat (encPair pairEnc pairEnc)
abbrev armEnc := encPair pairEnc (encPair encNat nodeCode)
abbrev bidEnc := encPair headerEnc (encPair encRat (encPair armEnc armEnc))
abbrev sheetEnc := encList bidEnc
abbrev docketEnc := encPair addrEnc sheetEnc
abbrev auctionEnc := encPair edgeInputCode docketEnc

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList

theorem strings_time : ComputableInPolyTime strings sheetEnc (encList wireEnc) := by
  have hb := fst sheetEnc encNat
  have hk := snd sheetEnc encNat
  have hr := (listGetD_binary (encA:=bidEnc) stub hb hk).fst'
  exact mapWith ((hk.prod hr.fst').prod hr.snd') id'
    (binary_range.comp (length_list bidEnc))

theorem trigger_time :
    ComputableInPolyTime (fun p : Arm × Wire => triggered p.1 (p.2.1.2,p.2.2))
      (encPair armEnc wireEnc) encBool := by
  have ha := fst armEnc wireEnc
  have hw := snd armEnc wireEnc
  have x := contains ha.snd'.snd' hw.snd'.snd'.fst'
  have y := contains ha.snd'.snd' hw.snd'.snd'.snd'
  exact bool_and' (beq hw.fst'.snd' ha.snd'.fst') (bool_or' x y)

theorem rule_time :
    ComputableInPolyTime (fun p : List Wire × Arm => armRule p.1 p.2)
      (encPair (encList wireEnc) armEnc) ruleEnc := by
  have hw := fst (encList wireEnc) armEnc
  have ha := snd (encList wireEnc) armEnc
  have sel := filterWith trigger_time ha hw
  have hp := fst pairEnc (encPair pairEnc pairEnc)
  exact ha.fst'.prod ((ComputableInPolyTime.map (hp.snd'.prod hp.fst')).comp sel)

attribute [local irreducible] strings armRule

theorem priceTags_time : ComputableInPolyTime priceTags sheetEnc ratListEnc :=
  ComputableInPolyTime.map (snd headerEnc (encPair encRat (encPair armEnc armEnc))).fst'

theorem slips_time : ComputableInPolyTime slips sheetEnc (encList ticketEnc) := by
  have hb := fst sheetEnc encNat
  have hk := snd sheetEnc encNat
  have hr := (listGetD_binary (encA:=bidEnc) stub hb hk).snd'.snd'
  have hw := strings_time.comp hb
  have hl := rule_time.comp (hw.prod hr.fst')
  have hh := rule_time.comp (hw.prod hr.snd')
  exact mapWith (hk.prod (hl.prod hh)) id' (binary_range.comp (length_list bidEnc))

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.slips_time
