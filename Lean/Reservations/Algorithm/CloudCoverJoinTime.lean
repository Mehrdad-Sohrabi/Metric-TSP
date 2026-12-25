import CloudCoverSignedData
import CloudCoverEdgesTime
import CloudFlexTotals
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Complexity of the complete table and of reading out a maximum
signed even subgraph, measured in the binary rational input size. -/
namespace Reservations.Paper.SignedJoin
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP
set_option maxHeartbeats 1800000
set_option maxRecDepth 8200

abbrev signedItemEnc := encPair encNat (encPair pairEnc encRat)
abbrev itemsEnc := encList signedItemEnc
abbrev instanceEnc := encPair encUnary itemsEnc
abbrev simpleEnc := encPair pricesEnc linksCode
abbrev matchEnc := encPair (encPair encUnary pairEnc) signedItemEnc

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList indices

theorem positive_poly : ComputableInPolyTime positive signedItemEnc encBool :=
  rat_lt' (const 0) (snd encNat (encPair pairEnc encRat)).snd'

theorem magnitude_poly : ComputableInPolyTime magnitude signedItemEnc encRat :=
  let r := (snd encNat (encPair pairEnc encRat)).snd'
  ite_decide positive_poly r (rat_sub' (const 0) r)

theorem leg_poly (b : Bool) :
    ComputableInPolyTime (fun p : ℕ × Item => leg p.1 b p.2)
      (encPair encUnary signedItemEnc) pairEnc := by
  have n := unary_to_binary.comp (fst encUnary signedItemEnc)
  have r := snd encUnary signedItemEnc
  have x := r.snd'.fst'
  have m := binary_add' n r.fst'
  cases b
  · exact x.fst'.prod m
  exact x.snd'.prod m

theorem samePair_poly :
    ComputableInPolyTime (fun p : Pair × Pair => samePair p.1 p.2)
      (encPair pairEnc pairEnc) encBool := by
  have e := fst pairEnc pairEnc
  have f := snd pairEnc pairEnc
  exact bool_or' (beq e f) (beq e (f.snd'.prod f.fst'))

attribute [local irreducible] leg magnitude samePair positive

theorem leg_match_poly (b : Bool) :
    ComputableInPolyTime (fun p : (ℕ × Pair) × Item => samePair p.1.2 (leg p.1.1 b p.2))
      matchEnc encBool := by
  have q := fst (encPair encUnary pairEnc) signedItemEnc
  have r := snd (encPair encUnary pairEnc) signedItemEnc
  exact samePair_poly.comp (q.snd'.prod ((leg_poly b).comp (q.fst'.prod r)))

theorem lookup_poly :
    ComputableInPolyTime (fun p : Instance × Pair => lookup p.1 p.2)
      (encPair instanceEnc pairEnc) encRat := by
  have p := fst instanceEnc pairEnc
  have q := p.fst'.prod (snd instanceEnc pairEnc)
  have inside := anyWith (bool_or' (leg_match_poly false) (leg_match_poly true)) q p.snd'
  have w := magnitude_poly.comp (snd (encPair encUnary pairEnc) signedItemEnc)
  have price := ComputableInPolyTime.ite (leg_match_poly false) w (const 0)
  have penalty := rat_add' (const 1)
    (rationalSum_poly.comp ((ComputableInPolyTime.map magnitude_poly).comp p.snd'))
  exact ComputableInPolyTime.ite inside (rationalSum_poly.comp (mapWith price q p.snd')) penalty

attribute [local irreducible] lookup

theorem request_poly : ComputableInPolyTime request instanceEnc simpleEnc := by
  have n := fst encUnary itemsEnc
  have r := snd encUnary itemsEnc
  have count := unary_add' n ((length_list signedItemEnc).comp r)
  have w := mapWith lookup_poly id' (indices_poly.comp count)
  have yes := (ComputableInPolyTime.filter positive_poly).comp r
  have legs := (listAppend pairEnc).comp
    ((mapWith (leg_poly false) n yes).prod (mapWith (leg_poly true) n yes))
  exact (count.prod w).prod legs

theorem revised_poly :
    ComputableInPolyTime (fun p : (ℕ × Edges) × Item => revised p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary linksCode) signedItemEnc) encBool := by
  have q := fst (encPair encUnary linksCode) signedItemEnc
  have r := snd (encPair encUnary linksCode) signedItemEnc
  have a := positive_poly.comp r
  have b := anyWith samePair_poly ((leg_poly false).comp (q.fst'.prod r)) q.snd'
  apply (ComputableInPolyTime.ite a (bool_not.comp b) b).of_enc_eq
  rintro ⟨⟨n,L⟩,r⟩
  change encBool (positive r ^^ L.any (samePair (leg n false r))) =
    encBool (if positive r then !L.any (samePair (leg n false r)) else
      L.any (samePair (leg n false r)))
  cases positive r <;> cases L.any (samePair (leg n false r)) <;> rfl

attribute [local irreducible] request revised

theorem select_poly {solve : JoinSolver} (hs : ComputableInPolyTime solve simpleEnc linksCode) :
    ComputableInPolyTime (select solve) instanceEnc nodeCode := by
  have p := (fst encUnary itemsEnc).prod (hs.comp request_poly)
  have t := filterWith revised_poly p (snd encUnary itemsEnc)
  exact (ComputableInPolyTime.map (fst encNat (encPair pairEnc encRat))).comp t

end
end Reservations.Paper.SignedJoin
#print axioms Reservations.Paper.SignedJoin.select_poly
