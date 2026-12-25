import CloudWallProgram
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Binary polynomial time for proposal selection, ancestor lookup and
the exact list of arguments of the realized score. -/
namespace Reservations.Paper.Proposals
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1800000

abbrev ticketCode := encPair encRat (encPair nodeCode sidesCode)
abbrev ticketsCode := encList ticketCode
abbrev placeCode := encPair encRat nodeCode
abbrev auctionCode := encPair placeCode ticketsCode
abbrev auctionsCode := encList auctionCode
abbrev offerCode := encPair placeCode ticketCode
abbrev offersCode := encList offerCode
abbrev scoredCode := encPair encRat (encPair nodeCode (encPair nodeCode (encPair nodeCode sidesCode)))
abbrev parentCode := encPair (encPair encUnary offersCode) offerCode

section
attribute [local irreducible] encNat encRat encUnary encList encPair contained

theorem maxima_poly : ComputableInPolyTime maxima ticketsCode ticketsCode := by
  have test := rat_lt' (fst ticketCode ticketCode).fst' (snd ticketCode ticketCode).fst'
  have bad := filterWith test (snd ticketsCode ticketCode) (fst ticketsCode ticketCode)
  exact filterWith ((listIsEmpty' ticketCode).comp bad) id' id'

attribute [local irreducible] maxima

theorem best_poly : ComputableInPolyTime best ticketsCode ticketCode :=
  listHeadDWithInput maxima_poly (const ((0,[],[],[]) : Ticket))

attribute [local irreducible] best

theorem collect_poly : ComputableInPolyTime collect auctionsCode offersCode := by
  have good := bool_not.comp ((listIsEmpty' ticketCode).comp (snd placeCode ticketsCode))
  have pick := (fst placeCode ticketsCode).prod (best_poly.comp (snd placeCode ticketsCode))
  exact (ComputableInPolyTime.map pick).comp (ComputableInPolyTime.filter good)

theorem overlaps_poly :
    ComputableInPolyTime (fun p : (ℕ × Cell) × Cell => overlaps p.1.1 p.1.2 p.2)
      (encPair inclusionCode nodeCode) encBool := by
  have z := fst sidesCode encNat
  have i := snd sidesCode encNat
  have test := bool_and' (contains z.fst' i) (contains z.snd' i)
  have h := fst inclusionCode nodeCode
  have L := filterWith test (h.snd'.prod (snd inclusionCode nodeCode)) (binary_range.comp h.fst')
  exact bool_not.comp ((listIsEmpty' encNat).comp L)

attribute [local irreducible] collect overlaps

theorem above_poly :
    ComputableInPolyTime (fun p : (ℕ × Offer) × Cell => above p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary offerCode) nodeCode) encBool := by
  have h := fst (encPair encUnary offerCode) nodeCode
  have D := snd (encPair encUnary offerCode) nodeCode
  have k := h.fst'.prod D
  have U := h.snd'.fst'.snd'
  exact bool_and' (fit_poly.comp ((h.fst'.prod U).prod D))
    (bool_and' (bool_not.comp (fit_poly.comp (k.prod U)))
      (overlaps_poly.comp (k.prod h.snd'.snd'.snd'.fst')))

attribute [local irreducible] above

theorem ancestors_poly :
    ComputableInPolyTime (fun p : (ℕ × List Offer) × Offer => ancestors p.1.1 p.1.2 p.2)
      parentCode nodesCode := by
  have h := fst (encPair encUnary offersCode) offerCode
  have a := snd (encPair encUnary offersCode) offerCode
  have ys := (ComputableInPolyTime.map (fst placeCode ticketCode).snd').comp h.snd'
  have K := filterWith above_poly (h.fst'.prod a) ys
  exact (cons nodeCode).comp ((binary_range.comp h.fst').prod K)

theorem innermost_poly :
    ComputableInPolyTime (fun p : ℕ × Cells => innermost p.1 p.2)
      (encPair encUnary nodesCode) nodesCode := by
  have h := fst (encPair encUnary nodesCode) nodeCode
  have a := snd (encPair encUnary nodesCode) nodeCode
  have bad := filterWith (bool_not.comp fit_poly) (h.fst'.prod a) h.snd'
  exact filterWith ((listIsEmpty' nodeCode).comp bad) id' (snd encUnary nodesCode)

attribute [local irreducible] ancestors innermost

theorem parent_poly :
    ComputableInPolyTime (fun p : (ℕ × List Offer) × Offer => parent p.1.1 p.1.2 p.2)
      parentCode nodeCode := by
  have n := (fst (encPair encUnary offersCode) offerCode).fst'
  exact listHeadDWithInput (innermost_poly.comp (n.prod ancestors_poly)) (binary_range.comp n)

attribute [local irreducible] parent

theorem render_poly :
    ComputableInPolyTime (fun p : (ℕ × List Offer) × Offer => render p.1.1 p.1.2 p.2)
      parentCode scoredCode := by
  have a := snd (encPair encUnary offersCode) offerCode
  exact a.fst'.fst'.prod (a.fst'.snd'.prod (a.snd'.snd'.fst'.prod
    (parent_poly.prod a.snd'.snd'.snd')))

attribute [local irreducible] render

theorem listing_poly :
    ComputableInPolyTime (fun p : ℕ × List Row => listing p.1 p.2)
      (encPair encUnary auctionsCode) (encList scoredCode) := by
  have A := collect_poly.comp (snd encUnary auctionsCode)
  exact mapWith render_poly ((fst encUnary auctionsCode).prod A) A

end
end Reservations.Paper.Proposals
#print axioms Reservations.Paper.Proposals.listing_poly
