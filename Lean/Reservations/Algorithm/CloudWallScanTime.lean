import CloudWallScan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Binary-time bounds for all regional comparisons, filters and mappings. -/
namespace Reservations.Paper.Proposals
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2400000
set_option maxRecDepth 5900
abbrev districtCode := encPair placeCode (encPair encBool encRat)
abbrev sceneCode := encPair graphCode (encPair encNat nodesCode)
abbrev profileCode := encPair sidesCode (encPair encBool (encList rowCode))
abbrev panelCode := encPair (encPair sceneCode districtCode) profileCode
abbrev tripleCode := encPair encRat (encPair encRat encRat)
abbrev flagCode := encPair (encPair encBool encRat) encBool
abbrev checksCode := encPair (encPair encUnary nodesCode) sidesCode
abbrev bundleEnc := encPair districtCode (encPair nodesCode (encList profileCode))
abbrev scanCode := encPair sceneCode (encList bundleEnc)

section
attribute [local irreducible] encNat encRat encUnary encList encPair contained overlaps minus
  crossing mass

theorem terrain_poly :
    ComputableInPolyTime (fun p : Graph × Cell => terrain p.1 p.2)
      (encPair graphCode nodeCode) encRat := by
  have x := fst graphCode nodeCode
  have a := snd graphCode nodeCode
  have out := minus_poly.comp (x.fst'.prod a)
  exact rat_sub' (crossing_poly.comp (x.prod (a.prod out))) (const 2)

theorem omitted_poly : ComputableInPolyTime omitted encRat encRat := by
  have f := rat_sub' (const 1) (id' (encIn:=encRat))
  exact (ite_decide (rat_le' (const 0) f) f (const 0)).of_enc_eq
    (fun _ => by simp only [omitted,max_def])

attribute [local irreducible] omitted terrain

theorem toll_poly :
    ComputableInPolyTime (fun p : ℚ × ℚ × ℚ => toll p.1 p.2.1 p.2.2)
      tripleCode encRat := by
  have e := fst encRat (encPair encRat encRat)
  have r := (snd encRat (encPair encRat encRat)).fst'
  have b := (snd encRat (encPair encRat encRat)).snd'
  have a := rat_mul' (rat_add' (const 0.122) (omitted_poly.comp b)) r
  have c := rat_sub' (rat_sub' b (const 1)) (rat_div' e (const 2))
  simp only [toll,max_def]
  exact ite_decide (rat_lt' (const 0.0091) r) (rat_sub' r (const (0.0091/2)))
    (ite_decide (rat_lt' b (const 0.91)) (rat_div' r (const 2))
      (ite_decide (rat_le' a c) c a))

theorem relief_poly : ComputableInPolyTime relief encRat encRat := by
  have x := id' (encIn:=encRat)
  have low := rat_lt' (const 0.28299968382075) x
  have l1 := bool_and' low (rat_lt' x (const 0.4))
  have l2 := bool_and' low (rat_lt' x (const 0.312))
  have g := rat_add' (const 0.009) (rat_mul' (const 0.05) (rat_sub' x (const 0.282)))
  have u := ComputableInPolyTime.ite l1 g (const 0)
  have v := ComputableInPolyTime.ite l2 (const (encOut:=encRat) (0.06035:ℚ)) (const 0)
  exact (rat_add' u v).of_enc_eq (fun _ => by simp only [relief,Bool.and_eq_true,decide_eq_true_eq])

attribute [local irreducible] toll relief

theorem penalty_poly :
    ComputableInPolyTime (fun p : Graph × Cell × Cell => penalty p.1 p.2.1 p.2.2)
      flowCode encRat := by
  have x := fst graphCode sidesCode
  have k := snd graphCode sidesCode
  have out := minus_poly.comp (x.fst'.prod k.fst')
  have b := crossing_poly.comp (x.prod (k.snd'.prod out))
  have e := terrain_poly.comp (x.prod k.fst')
  have r := terrain_poly.comp (x.prod k.snd')
  exact rat_add' (omitted_poly.comp b) (toll_poly.comp (e.prod (r.prod b)))

attribute [local irreducible] penalty

theorem gap_poly : ComputableInPolyTime gap panelCode tripleCode := by
  have p := id' (encIn:=panelCode)
  have x := p.fst'.fst'.fst'
  have d := p.fst'.snd'.fst'.snd'
  have a := p.snd'.fst'
  have m := mass_poly.comp ((x.fst'.prod (binary_range.comp x.fst')).prod p.snd'.snd'.snd')
  have e := terrain_poly.comp (x.prod d)
  have u := rat_sub' m (rat_div' e (const 2))
  have l := penalty_poly.comp (x.prod (d.prod a.fst'))
  have r := penalty_poly.comp (x.prod (d.prod a.snd'))
  exact e.prod (u.prod (rat_sub' (rat_sub' u (rat_add' l r)) e))

theorem qualifies_poly :
    ComputableInPolyTime (fun p : ((Bool × ℚ) × Bool) × ℚ × ℚ × ℚ =>
      qualifies p.1.1 p.1.2 p.2) (encPair flagCode tripleCode) encBool := by
  have p := fst flagCode tripleCode
  have a := snd flagCode tripleCode
  have e := a.fst'
  have u := a.snd'.fst'
  have g := a.snd'.snd'
  have ok := bool_or' (bool_not.comp p.fst'.fst')
    (rat_le' (rat_add' (rat_mul' (const 2) u) e) p.fst'.snd')
  have low := bool_and' (rat_le' e (const 0.24)) (bool_and' (rat_lt' (const 0) g) ok)
  have mid := bool_and' (rat_lt' (const 0.28299968382075) e) p.snd'
  exact bool_and' (rat_le' e (const 0.4)) (bool_and' (rat_le' u (const (1/2)))
    (bool_and' (rat_lt' (rat_neg' (relief_poly.comp e)) g) (bool_or' low mid)))

attribute [local irreducible] gap qualifies

theorem enabled_poly : ComputableInPolyTime enabled panelCode encBool := by
  have p := id' (encIn:=panelCode)
  have k := p.fst'.fst'.snd'
  have d := p.fst'.snd'
  exact bool_and' (bool_not.comp (contains d.fst'.snd' k.fst'))
    (qualifies_poly.comp ((d.snd'.prod p.snd'.snd'.fst').prod gap_poly))

theorem cuts_poly :
    ComputableInPolyTime (fun p : (ℕ × Cell × Cell) × Cell =>
      cuts p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary sidesCode) nodeCode) encBool := by
  have x := fst (encPair encUnary sidesCode) nodeCode
  have d := x.fst'.prod (snd (encPair encUnary sidesCode) nodeCode)
  have y := minus_poly.comp (x.fst'.prod ((listAppend encNat).comp x.snd'))
  exact bool_and' (bool_not.comp (overlaps_poly.comp (d.prod x.snd'.fst')))
    (bool_and' (bool_not.comp (fit_poly.comp (d.prod x.snd'.snd')))
      (bool_not.comp (fit_poly.comp (d.prod y))))

attribute [local irreducible] cuts enabled

theorem respects_poly :
    ComputableInPolyTime (fun p : (ℕ × Cells) × Cell × Cell =>
      respects p.1.1 p.1.2 p.2.1 p.2.2) checksCode encBool := by
  have x := fst (encPair encUnary nodesCode) sidesCode
  have y := snd (encPair encUnary nodesCode) sidesCode
  exact (listIsEmpty' nodeCode).comp (filterWith cuts_poly (x.fst'.prod y) x.snd')

theorem opening_poly :
    ComputableInPolyTime (fun p : Panel × Cell => opening p.1 p.2)
      (encPair panelCode nodeCode) encBool := by
  have p := fst panelCode nodeCode
  have i := snd panelCode nodeCode
  have x := p.fst'.fst'.fst'
  have d := p.fst'.snd'.fst'.snd'
  have f := p.snd'.snd'.snd'
  have y := minus_poly.comp (x.fst'.prod ((listAppend encNat).comp (d.prod i)))
  have v := crossing_poly.comp (x.prod (i.prod y))
  have m := mass_poly.comp ((x.fst'.prod i).prod f)
  have l := mass_poly.comp ((x.fst'.prod y).prod f)
  have e := rat_sub' (terrain_poly.comp (x.prod d)) (terrain_poly.comp (x.prod i))
  exact bool_and' (rat_lt' v (const 1))
    (bool_or' (rat_lt' (rat_mul' (const 2) m) (rat_sub' (const 1) v))
      (rat_lt' (rat_mul' (const 2) l) (rat_div' e (const 2))))

attribute [local irreducible] opening respects

theorem test_poly :
    ComputableInPolyTime (fun p : Panel × Cell => test p.1 p.2)
      (encPair panelCode nodeCode) encBool := by
  have p := fst panelCode nodeCode
  have i := snd panelCode nodeCode
  have n := p.fst'.fst'.fst'.fst'
  have d := p.fst'.snd'.fst'.snd'
  have k := p.fst'.fst'.snd'
  have a := n.prod i
  have g := respects_poly.comp ((n.prod k.snd').prod (d.prod i))
  exact bool_and' (overlaps_poly.comp (a.prod i))
    (bool_and' (bool_not.comp (overlaps_poly.comp (a.prod d)))
      (bool_and' (bool_not.comp (contains i k.fst')) (bool_and' g opening_poly)))

attribute [local irreducible] test

theorem issue_poly :
    ComputableInPolyTime (fun p : Panel × Cells => issue p.1 p.2)
      (encPair panelCode nodesCode) ticketsCode := by
  have p := fst panelCode nodesCode
  have g := (gap_poly.comp p).snd'.snd'
  have r := filterWith test_poly p (snd panelCode nodesCode)
  have x := fst ticketCode nodeCode
  have y := snd ticketCode nodeCode
  have s := mapWith (x.fst'.prod (y.prod x.snd'.snd')) (g.prod ((const []).prod p.snd'.fst')) r
  exact ComputableInPolyTime.ite (enabled_poly.comp p) s (const [])

attribute [local irreducible] issue

theorem prepare_poly :
    ComputableInPolyTime (fun p : Scene × Bundle => prepare p.1 p.2)
      (encPair sceneCode bundleEnc) auctionCode := by
  have c := fst (encPair sceneCode bundleEnc) profileCode
  have q := snd (encPair sceneCode bundleEnc) profileCode
  have chain := issue_poly.comp (((c.fst'.prod c.snd'.fst').prod q).prod c.snd'.snd'.fst')
  have b := snd sceneCode bundleEnc
  exact b.fst'.fst'.prod (flatMapWith chain id' b.snd'.snd')

attribute [local irreducible] prepare listing

theorem scan_poly :
    ComputableInPolyTime (fun p : Scene × List Bundle => scan p.1 p.2)
      scanCode (encList scoredCode) := by
  have c := fst sceneCode (encList bundleEnc)
  have L := mapWith prepare_poly c (snd sceneCode (encList bundleEnc))
  exact listing_poly.comp (c.fst'.fst'.prod L)

end
end Reservations.Paper.Proposals
#print axioms Reservations.Paper.Proposals.scan_poly
