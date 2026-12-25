import CloudFlexForkOffers
import CloudFlexCashPartsTime
import CloudBlockForkTime
import CloudJointReceiptTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Running time of the two replacement purchases and their test -/
namespace Reservations.Paper.Basis.Pendant
open Flex Flex.Measure Cable ScanPrice Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2750000
set_option maxRecDepth 13600

abbrev taskCode := encPair sidesCode (encPair sidesCode (encPair sidesCode nodeCode))
abbrev cartCode := encPair tenderCode (encList rowEnc)
abbrev packetCode := encPair cartCode taskCode
abbrev retainCode := encPair cartCode sidesCode

section
attribute [local irreducible] encList encPair encRat encNat encBool encUnary
attribute [local irreducible] Cash.keep Cash.away Cash.backup Cash.purchase Cash.testFee Receipt.pairs

theorem cards_poly :
    ComputableInPolyTime (fun p : Cart × Task => cards p.1 p.2)
      packetCode Basis.testCode := by
  have d := fst cartCode taskCode
  have t := snd cartCode taskCode
  have n := d.fst'.fst'.fst'.fst'.fst'.fst'
  have link := Cash.backup_poly.comp ((n.prod d.snd').prod t.fst')
  have pairs := Receipt.pairs_poly.comp (t.fst'.fst'.prod t.snd'.snd'.snd')
  exact link.prod (t.fst'.fst'.prod pairs)

theorem retains_poly :
    ComputableInPolyTime (fun p : Cart × Arc => retains p.1 p.2)
      retainCode (encPair linksCode encRat) := by
  have d := fst cartCode sidesCode
  have n := d.fst'.fst'.fst'.fst'.fst'.fst'
  have away := filterWith Cash.away_poly (n.prod (snd cartCode sidesCode).fst') d.snd'
  exact Cash.keep_poly.comp (d.fst'.prod away)

attribute [local irreducible] cards retains

theorem packet_poly :
    ComputableInPolyTime (fun p : Cart × Task => packet p.1 p.2)
      packetCode Retail.quoteCode := by
  have d := fst cartCode taskCode
  have t := snd cartCode taskCode
  have old := retains_poly.comp (d.prod t.fst')
  have a := Cash.purchase_poly.comp (d.fst'.prod t.snd'.fst')
  have b := Cash.purchase_poly.comp (d.fst'.prod t.snd'.snd'.fst')
  have newLinks := (cons indexCode).comp
    (a.fst'.prod ((cons indexCode).comp (b.fst'.prod (const []))))
  have links := (listAppend indexCode).comp (old.fst'.prod newLinks)
  have tests := (cons Basis.testCode).comp (cards_poly.prod (const []))
  have bill := rat_add' (rat_add' old.snd' (rat_add' a.snd' b.snd'))
    (Cash.testFee_poly.comp (d.fst'.prod cards_poly))
  exact (links.prod tests).prod bill

attribute [local irreducible] Cable.odd

theorem order_poly :
    ComputableInPolyTime (fun p : Rows × Shape => order p.1 p.2)
      (encPair linksCode shapeEnc) taskCode := by
  have a := snd linksCode shapeEnc
  have u := a.fst'.fst'
  have w := a.fst'.snd'
  have v := a.snd'.fst'.fst'
  have y := a.snd'.fst'.snd'
  have x := a.snd'.snd'.fst'
  have z := a.snd'.snd'.snd'
  have odd := odd_poly.comp (u.prod (fst linksCode shapeEnc))
  have first := (listAppend encNat).comp (x.prod z)
  have all := (listAppend encNat).comp (first.prod w)
  have some := (listAppend encNat).comp (x.prod w)
  exact ite' odd (a.fst'.prod ((v.prod w).prod ((y.prod w).prod all)))
    (a.fst'.prod ((v.prod w).prod ((u.prod z).prod some)))

attribute [local irreducible] order packet

theorem tendered_poly :
    ComputableInPolyTime (fun p : (Cart × Rows) × Shape => tendered p.1.1 p.1.2 p.2)
      (encPair (encPair cartCode linksCode) shapeEnc) Retail.quoteCode := by
  have d := fst (encPair cartCode linksCode) shapeEnc
  exact packet_poly.comp (d.fst'.prod (order_poly.comp (d.snd'.prod (snd _ _))))

end
end Reservations.Paper.Basis.Pendant
#print axioms Reservations.Paper.Basis.Pendant.packet_poly
#print axioms Reservations.Paper.Basis.Pendant.tendered_poly
