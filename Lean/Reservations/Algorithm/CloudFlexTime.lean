import CloudFlexPoleTime
import CloudFlexTotals
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Polynomial-time construction of the live direction tables

One fixed table of unobstructed directions serves every subset of
retained ancestors. Only lists of binary city sets, split indices and
rational shares occur in this program.
-/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1900000

abbrev signalEnc := encPair sidesCode (encList rowCode)
abbrev signalsEnc := signalsCode
abbrev cutEnc := splitCode
abbrev cutsEnc := cutsCode
abbrev dataEnc := dataCode
abbrev wallContextEnc := encPair (encPair encUnary nodesCode) nodeCode
abbrev stepDataEnc := encPair wallContextEnc dataEnc
abbrev queryEnc := encPair (encPair wallContextEnc signalsEnc) cutEnc
abbrev testsCode := encPair (encList (encPair indexCode (encList rowCode)))
  (encPair (encList (encPair indexCode (encList sidesCode))) (encList rowCode))
abbrev npCode := encPair encUnary sidesCode
abbrev Check := (((ℕ × Cells) × Cell) × List Signal) × Split

section
attribute [local irreducible] encUnary encNat encRat encList encPair

theorem contained_poly :
    ComputableInPolyTime (fun p : ℕ × Cell × Cell => contained p.1 p.2.1 p.2.2)
      npCode encBool :=
  fit_poly.comp (((fst encUnary sidesCode).prod (snd encUnary sidesCode).fst').prod
    (snd encUnary sidesCode).snd')

theorem mass_poly :
    ComputableInPolyTime (fun q : (ℕ × Cell) × Shares => mass q.1.1 q.2 q.1.2)
      (encPair inclusionCode (encList rowCode)) encRat :=
  by
    have hrow := snd inclusionCode rowCode
    have hp := fst inclusionCode rowCode
    have ht := fit_poly.comp ((hp.fst'.prod hrow.fst').prod hp.snd')
    have hw := ComputableInPolyTime.ite ht hrow.snd' (const 0)
    exact rationalSum_poly.comp (mapWith hw (fst inclusionCode (encList rowCode))
      (snd inclusionCode (encList rowCode)))

attribute [local irreducible] contained mass

theorem blocks_poly :
    ComputableInPolyTime (fun p : (ℕ × Cell × Cell) × Cell => blocks p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair npCode nodeCode) encBool := by
  have hp := fst npCode nodeCode
  have he := snd npCode nodeCode
  have hn := hp.fst'
  have hd := hp.snd'.fst'
  have hu := hp.snd'.snd'
  have ha := contained_poly.comp (hn.prod (hd.prod he))
  have hb := contained_poly.comp (hn.prod (he.prod hd))
  have hc := contained_poly.comp (hn.prod (he.prod hu))
  exact bool_and' ha (bool_and' (bool_not.comp hb) hc)

attribute [local irreducible] blocks

theorem live_poly :
    ComputableInPolyTime
      (fun p : (((ℕ × Cells) × Cell) × Split) × Signal =>
        live p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair wallContextEnc cutEnc) signalEnc) encBool := by
  have hp := fst (encPair wallContextEnc cutEnc) signalEnc
  have hq := snd (encPair wallContextEnc cutEnc) signalEnc
  have hn := hp.fst'.fst'.fst'
  have hK := hp.fst'.fst'.snd'
  have hD := hp.fst'.snd'
  have ht := hp.snd'.snd'
  have hx := filterWith blocks_poly (hn.prod (hD.prod hq.fst'.fst')) hK
  have ha := mass_poly.comp ((hn.prod ht.fst').prod hq.snd')
  have hb := mass_poly.comp ((hn.prod ht.snd').prod hq.snd')
  exact bool_and' ((listIsEmpty' nodeCode).comp hx)
    (bool_and' (rat_lt' (const 0) ha) (rat_lt' (const 0) hb))

attribute [local irreducible] live

theorem chosen_poly :
    ComputableInPolyTime
      (fun p : Check => chosen p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      queryEnc signalsEnc := by
  have hp := fst (encPair wallContextEnc signalsEnc) cutEnc
  have ht := snd (encPair wallContextEnc signalsEnc) cutEnc
  exact filterWith live_poly (hp.fst'.prod ht) hp.snd'

attribute [local irreducible] chosen

theorem values_poly :
    ComputableInPolyTime
      (fun p : Check => values p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      queryEnc (encList rowCode) := by
  have hp := (fst (encPair wallContextEnc signalsEnc) cutEnc).fst'
  have hq := snd inclusionCode signalEnc
  have h := mass_poly.comp ((fst inclusionCode signalEnc).prod hq.snd')
  exact mapWith (hq.fst'.snd'.prod h) (hp.fst'.fst'.prod hp.snd') chosen_poly

theorem places_poly :
    ComputableInPolyTime
      (fun p : Check => places p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      queryEnc (encList sidesCode) :=
  (ComputableInPolyTime.map (fst sidesCode (encList rowCode))).comp chosen_poly

attribute [local irreducible] values places

theorem tables_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × Cells) × Cell) × Data => tables p.1.1.1 p.1.1.2 p.1.2 p.2)
      stepDataEnc testsCode := by
  have hp := fst wallContextEnc dataEnc
  have hx := snd wallContextEnc dataEnc
  have hi := (snd (encPair wallContextEnc signalsEnc) cutEnc).fst'
  have hq := hp.prod hx.fst'
  have hw := mapWith (hi.prod values_poly) hq hx.snd'.fst'
  have ho := mapWith (hi.prod places_poly) hq hx.snd'.fst'
  exact hw.prod (ho.prod (values_poly.comp (hq.prod hx.snd'.snd')))
end

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.tables_poly
