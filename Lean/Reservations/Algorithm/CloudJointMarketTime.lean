import CloudJointMarket
import CloudJointMachineTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for rational quotient purchases -/
namespace Reservations.Paper.Cable.Market
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

abbrev quoteCode := encPair encRat indexCode
abbrev quotesCode := encList quoteCode
abbrev offerCode := encPair encBits (encPair encRat quotesCode)
abbrev lineCode := encPair encBits (encPair offerCode offerCode)
abbrev bookCode := encList lineCode
abbrev saleCode := encPair encBits (encPair encBits (encPair encBits
  (encPair indexCode (encPair indexCode linksCode))))

section
attribute [local irreducible] encBits encRat encNat encList encPair

variable {α : Type} {e : α ↪ List Bool} {better : α × α → Bool}

theorem best_poly (hb : ComputableInPolyTime better (encPair e e) encBool) (d : α) :
    ComputableInPolyTime (fun rows => best better rows d) (encList e) e := by
  have ys := filterWith hb (snd (encList e) e) (fst (encList e) e)
  have test := (listIsEmpty' e).comp ys
  have src : ComputableInPolyTime (fun l : List α => l) (encList e) (encList e) := id'
  exact listGetD_binary (encA:=e) d (filterWith test src src) (const 0)

theorem cheaper_poly :
    ComputableInPolyTime cheaper (encPair quoteCode quoteCode) encBool := by
  have l := fst quoteCode quoteCode
  have r := snd quoteCode quoteCode
  exact bool_or' (rat_lt' r.fst' l.fst') (bool_and' (decide_eq' l.fst' r.fst')
    (binary_lt' (tie_poly.comp l.snd') (tie_poly.comp r.snd')))

theorem low_poly : ComputableInPolyTime low quotesCode indexCode :=
  (best_poly cheaper_poly (0,(0,0))).snd'

theorem higher_poly : ComputableInPolyTime higher (encPair encBits encBits) encBool :=
  bool_not.comp (bits_lex_le.comp ((snd encBits encBits).prod (fst encBits encBits)))

theorem wins_poly : ComputableInPolyTime wins (encPair lineCode lineCode) encBool := by
  have l := fst lineCode lineCode
  have r := snd lineCode lineCode
  have a := l.snd'.fst'.fst'
  have b := r.snd'.fst'.fst'
  have u := l.snd'.fst'.snd'.fst'
  have v := r.snd'.fst'.snd'.fst'
  have key := bool_or' (higher_poly.comp (a.prod b))
    (bool_and' (decide_eq' a b) (higher_poly.comp (l.fst'.prod r.fst')))
  exact bool_or' (rat_lt' u v) (bool_and' (decide_eq' u v) key)

attribute [local irreducible] low higher cheaper wins

theorem eligible_poly : ComputableInPolyTime eligible lineCode encBool := by
  have f := snd encBits (encPair offerCode offerCode)
  have no := (listIsEmpty' quoteCode)
  exact bool_and' (bool_not.comp (no.comp f.fst'.snd'.snd'))
    (bool_not.comp (no.comp f.snd'.snd'.snd'))

theorem menu_poly : ComputableInPolyTime menu bookCode bookCode := by
  have hit := (ComputableInPolyTime.filter eligible_poly)
  have r : ComputableInPolyTime (fun x : Line => x) lineCode lineCode := id'
  have rev := r.fst'.prod (r.snd'.snd'.prod r.snd'.fst')
  have pair := (cons lineCode).comp (r.prod ((cons lineCode).comp (rev.prod (const []))))
  exact (flatten lineCode).comp ((ComputableInPolyTime.map pair).comp hit)

theorem pick_poly : ComputableInPolyTime pick bookCode lineCode :=
  (best_poly wins_poly ([],([],0,[]),([],0,[]))).comp menu_poly

theorem other_poly : ComputableInPolyTime other lineCode indexCode := by
  have r := snd encBits (encPair offerCode offerCode)
  exact low_poly.comp ((listAppend quoteCode).comp
    (r.fst'.snd'.snd'.prod r.snd'.snd'.snd'))

attribute [local irreducible] menu pick other

theorem supplement_poly :
    ComputableInPolyTime (fun p : Book × Line => supplement p.1 p.2)
      (encPair bookCode lineCode) linksCode := by
  have first := fst lineCode lineCode
  have second := snd lineCode lineCode
  have test := bool_not.comp (decide_eq' second.fst' first.fst')
  exact (ComputableInPolyTime.map other_poly).comp
    (filterWith test (snd bookCode lineCode) (fst bookCode lineCode))

theorem buy_poly : ComputableInPolyTime buy bookCode saleCode := by
  have r := pick_poly
  have e := low_poly.comp r.snd'.snd'.snd'.snd'
  have p := low_poly.comp r.snd'.fst'.snd'.snd'
  have src : ComputableInPolyTime (fun x : Book => x) bookCode bookCode := id'
  have extras := supplement_poly.comp (src.prod r)
  exact r.snd'.fst'.fst'.prod (r.snd'.snd'.fst'.prod
    (r.fst'.prod (e.prod (p.prod extras))))

end
end Reservations.Paper.Cable.Market
#print axioms Reservations.Paper.Cable.Market.buy_poly
