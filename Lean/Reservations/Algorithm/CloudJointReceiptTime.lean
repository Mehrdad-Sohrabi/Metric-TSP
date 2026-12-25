import CloudJointReceipt
import CloudJointTableTime
import CloudJointDispatchTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time bound for producing the restoration tests -/
namespace Reservations.Paper.Cable.Receipt
open Flex Market ChoicesAt Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1450000
set_option maxRecDepth 9500

abbrev cardCode := encPair specialCode srcCode
abbrev ticketCode := encPair encNat (encPair indexCode nodeCode)
abbrev priceCode := encPair quotesCode indexCode
abbrev orderCode := encPair quotesCode (encPair linksCode (encList commandCode))
abbrev otherCode := encPair historyCode (encList faceCode)
abbrev stockCode := encPair quotesCode (encPair (encList cardCode) (encList ticketCode))
abbrev inputCode := encPair stockCode (encPair dispatchCode answerCode)

section
attribute [local irreducible] encBits encRat encNat encList encUnary encPair

theorem compare_poly :
    ComputableInPolyTime (fun p : Index × Index => equal p.1 p.2)
      (encPair indexCode indexCode) encBool := by
  have a := fst indexCode indexCode
  have b := snd indexCode indexCode
  exact bool_or' (decide_eq' a b) (decide_eq' a (b.snd'.prod b.fst'))

theorem price_poly :
    ComputableInPolyTime (fun p : Quotes × Index => price p.1 p.2) priceCode encRat := by
  have test := compare_poly.comp ((fst indexCode quoteCode).prod (snd indexCode quoteCode).snd')
  have a := filterWith test (snd quotesCode indexCode) (fst quotesCode indexCode)
  exact (listGetD_binary (encA:=quoteCode) (0,(0,0)) a (const 0)).fst'

theorem cheap_poly :
    ComputableInPolyTime (fun p : Quotes × Index × Index => lowPrice p.1 p.2.1 p.2.2)
      (encPair quotesCode (encPair indexCode indexCode)) indexCode := by
  have q := fst quotesCode (encPair indexCode indexCode)
  have u := snd quotesCode (encPair indexCode indexCode)
  have a := price_poly.comp (q.prod u.fst')
  have b := price_poly.comp (q.prod u.snd')
  exact ite_decide (rat_le' a b) u.fst' u.snd'

theorem pairs_poly :
    ComputableInPolyTime (fun p : City × City => pairs p.1 p.2)
      (encPair nodeCode nodeCode) linksCode := by
  have make := (fst encNat encNat).prod (snd encNat encNat)
  have take := mapWith make (snd nodeCode encNat) (fst nodeCode encNat)
  exact flatMapWith take (snd nodeCode nodeCode) (fst nodeCode nodeCode)

attribute [local irreducible] price lowPrice command orderFrom equal pairs

theorem sold_poly :
    ComputableInPolyTime (fun p : Command × Ticket => sold p.1 p.2)
      (encPair commandCode ticketCode) (encPair indexCode nodeCode) := by
  have r := fst commandCode ticketCode
  have t := snd commandCode ticketCode
  have paid := orderFrom_poly.comp r.snd'.snd'
  have stock := paid.snd'.snd'
  exact ite' r.fst' t.snd' (stock.snd'.snd'.fst'.prod (unmask_poly.comp stock.fst'))

theorem ordinary_poly :
    ComputableInPolyTime (fun p : (Quotes × Rows × List Command) × Ticket =>
      ordinary p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair orderCode ticketCode) srcCode := by
  have a := fst orderCode ticketCode
  have t := snd orderCode ticketCode
  have r := listGetD_binary (encA:=commandCode) fallback
    ((listReverse commandCode).comp a.snd'.snd') t.fst'
  have p := (command_poly.comp r).fst'
  have sale := sold_poly.comp (r.prod t)
  have held := listGetD_binary (encA:=indexCode) (0,0) a.snd'.fst' t.fst'
  have first := compare_poly.comp (held.prod p.snd'.fst')
  have res := ite' first p.snd'.snd' p.snd'.fst'
  have alt := cheap_poly.comp (a.fst'.prod (res.prod sale.fst'))
  exact alt.prod (p.fst'.prod (pairs_poly.comp (p.fst'.prod sale.snd')))

theorem reversed_poly :
    ComputableInPolyTime (fun p : (History × List Face) × Card =>
      Receipt.other p.1.1 p.1.2 p.2) (encPair otherCode cardCode) srcCode := by
  have t := snd otherCode cardCode
  have q := fst otherCode cardCode
  have f := listGetD_binary (encA:=faceCode) default q.snd' t.fst'.fst'
  have on := live_poly.comp (q.fst'.prod f.fst')
  exact ite' (bool_and' on f.snd'.snd') t.snd' (special_poly.comp (q.fst'.prod t.fst'))

attribute [local irreducible] Receipt.other ordinary

theorem issue_poly : ComputableInPolyTime issue inputCode srcsCode := by
  have stock := fst stockCode (encPair dispatchCode answerCode)
  have last := snd stockCode (encPair dispatchCode answerCode)
  have stages := last.fst'.snd'.snd'
  have sites := mapWith reversed_poly (last.snd'.fst'.prod stages.snd') stock.snd'.fst'
  have ids := stock.fst'.prod (last.snd'.snd'.prod stages.fst')
  exact (listAppend srcCode).comp (sites.prod (mapWith ordinary_poly ids stock.snd'.snd'))

end
end Reservations.Paper.Cable.Receipt
#print axioms Reservations.Paper.Cable.Receipt.issue_poly
