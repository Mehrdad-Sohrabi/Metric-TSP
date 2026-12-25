import CloudKeepOpenOrder
import CloudKeepQuoteTime
import CloudBlockOpeningTime
import CloudFlexWalkRecordsTime
import CloudFlexRiseTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Bit complexity of all opening instructions -/
namespace Reservations.Paper.Basis.Pairs
open Flex Flex.Measure Cable ScanPrice Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2300000
set_option maxRecDepth 9700

abbrev offerCode := encPair arcCode ledgerCode
abbrev starterCode := encPair rateCode ledgerCode
abbrev instructionCode := encPair starterCode locationCode
abbrev minuteCode := encPair positionCode locationCode
abbrev calendarCode := encPair positionCode logCode
abbrev openingCode := encPair starterCode (encPair encUnary logCode)

section
attribute [local irreducible] encUnary encRat encList encNat encPair
attribute [local irreducible] first retained winner sale liveAt distinctCells outside access

theorem binary {α : Type} {enc : α ↪ List Bool} {f : α → Index}
    (hf : ComputableInPolyTime f enc positionCode) : ComputableInPolyTime f enc indexCode :=
  (unary_to_binary.comp hf.fst').prod (unary_to_binary.comp hf.snd')

theorem binary_sale : ComputableInPolyTime sale arcCode linksCode := by
  have i := binary (id' (encIn:=positionCode))
  have h := (ComputableInPolyTime.map i).comp sale_poly
  simpa [Function.comp_def] using h

theorem fee_poly :
    ComputableInPolyTime (fun p : Offer × Index => mateFee p.1 p.2)
      (encPair offerCode positionCode) encRat := by
  have h := fst offerCode positionCode
  have i := snd offerCode positionCode
  have r := first_poly.comp (h.fst'.prod i)
  have l := retained_poly.comp ((h.fst'.prod (h.snd'.prod (const false))).prod i)
  exact rat_add' r (rat_mul' h.fst'.fst'.snd' l)

attribute [local irreducible] mateFee

theorem cheapest_index :
    ComputableInPolyTime (fun a : Item => winner a (first a)) arcCode positionCode :=
  winner_poly (f:=first) (v:=id) id' first_poly

theorem takeMate_poly : ComputableInPolyTime takeMate offerCode indexCode := by
  have v := fst arcCode ledgerCode
  have a := winner_poly (f:=mateFee) v fee_poly
  have b := cheapest_index.comp v
  have p := rat_sub' (fee_poly.comp (id'.prod a)) (rat_mul' (const Column.B) v.fst'.snd')
  have q := first_poly.comp (v.prod b)
  exact binary (ite_decide (rat_le' p q) a b)

attribute [local irreducible] takeMate

theorem menus_poly :
    ComputableInPolyTime (fun p : (Rate × Ledger) × Location => menus p.1.1 p.1.2 p.2)
      instructionCode (encPair formCode formCode) := by
  have h := fst starterCode locationCode
  have p := snd starterCode locationCode
  have c := (flatten encNat).comp p.snd'.snd'
  have left := h.fst'.prod (p.fst'.fst'.prod c)
  have right := h.fst'.prod (p.fst'.snd'.prod c)
  have b := binary (cheapest_index.comp left)
  have t := binary (cheapest_index.comp right)
  have m := h.fst'.prod p.fst'
  have a := takeMate_poly.comp (m.prod h.snd')
  have even := binary_sale.comp left
  have odd := (listAppend indexCode).comp (even.prod (binary_sale.comp m))
  exact (a.prod (b.prod (p.fst'.fst'.prod even))).prod
    (t.prod (b.prod (p.fst'.fst'.prod odd)))

theorem city_side_poly :
    ComputableInPolyTime (fun p : (Rate × Location) × Cell => sideCity p.1.1 p.1.2 p.2)
      (encPair locationInput nodeCode) nodeCode := by
  have p := fst locationInput nodeCode
  have n := snd locationInput nodeCode
  exact (flatten encNat).comp (access_poly.comp ((p.fst'.prod p.snd'.snd'.fst').prod n))

theorem sides_poly :
    ComputableInPolyTime (fun p : Rate × Location => sideCities p.1 p.2)
      locationInput nodesCode := by
  have p := snd rateCode locationCode
  have hit := filterWith outside_poly id' p.snd'.fst'
  have data := mapWith city_side_poly id' hit
  exact distinctCells_poly.comp ((fst rateCode locationCode).fst'.fst'.prod data)

theorem attachment_poly :
    ComputableInPolyTime (fun p : (Rate × Location) × Cell => attachment p.1.1 p.1.2 p.2)
      (encPair locationInput nodeCode) indexCode := by
  have p := fst locationInput nodeCode
  have ends := (listAppend encNat).comp p.snd'.fst'
  exact binary (cheapest_index.comp (p.fst'.prod (ends.prod (snd locationInput nodeCode))))

theorem ticket_poly :
    ComputableInPolyTime (fun p : (Rate × Ledger) × Location => ticket p.1.1 p.1.2 p.2)
      instructionCode ticketCode := by
  have p := (fst starterCode locationCode).fst'.prod (snd starterCode locationCode)
  exact (mapWith attachment_poly p (sides_poly.comp p)).prod menus_poly

attribute [local irreducible] ticket

theorem moment_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × Location => moment p.1 p.2)
      minuteCode encUnary := by
  have z := fst positionCode locationCode
  have f := liveAt_poly.comp (snd positionCode locationCode)
  exact unary_sub' z.snd' ((length_list nodeCode).comp
    (distinctCells_poly.comp (z.fst'.prod f)))

theorem slot_poly :
    ComputableInPolyTime (fun p : Calendar × ℕ => slot p.1 p.2) (encPair calendarCode encUnary)
      logCode := by
  have p := fst (encPair calendarCode encUnary) locationCode
  have a := moment_poly.comp (p.fst'.fst'.prod (snd (encPair calendarCode encUnary) locationCode))
  exact filterWith (decide_eq' a p.snd') id' (fst calendarCode encUnary).snd'

attribute [local irreducible] slot

theorem times_poly : ComputableInPolyTime times calendarCode (encList encUnary) := by
  have test := bool_not.comp ((listIsEmpty' locationCode).comp slot_poly)
  exact filterWith test id' (range.comp (unary_add' (fst positionCode logCode).snd' (const 1)))

theorem book_poly : ComputableInPolyTime book calendarCode logCode :=
  mapWith (listHeadDWithInput slot_poly (const (([],[]),[],[]))) id' times_poly

theorem prepare_poly : ComputableInPolyTime prepare openingCode ticketsCode := by
  have h := fst starterCode (encPair encUnary logCode)
  have p := snd starterCode (encPair encUnary logCode)
  have b := book_poly.comp ((h.fst'.fst'.fst'.prod p.fst').prod p.snd')
  exact mapWith ticket_poly h b

end
end Reservations.Paper.Basis.Pairs
#print axioms Reservations.Paper.Basis.Pairs.prepare_poly
