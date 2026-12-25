import Shift.Mark

/-! # Polynomial time for the site encoding and maximum stage -/
namespace Reservations.ShiftMachine
open Turing Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] encUnary encRat encNat encList encPair between

abbrev eventEnc := encPair encRat recordEnc
abbrev eventListEnc := encList eventEnc
abbrev markInput := encPair encUnary (encPair encRat Price.pairEnc)
abbrev markEnc := encPair encNat encNat
abbrev marksEnc := encList markEnc

theorem historyRows_poly : ComputableInPolyTime historyRows layoutEnc eventListEnc := by
  have hp := (fst blockEnc stateEnc).fst'
  have hl := (snd blockEnc stateEnc).snd'
  have hm := mapWith (f := fun p : Event => p) id' hp hl
  exact (ComputableInPolyTime.flatten eventEnc).comp (ComputableInPolyTime.map hm)

theorem liveSize_poly :
    ComputableInPolyTime (fun p : ℕ × Event => liveSize p.1 p.2)
      (encPair encUnary eventEnc) encUnary := by
  have hf := (ComputableInPolyTime.flatten encNat).comp (snd encUnary eventEnc).snd'.fst'
  have hr := Join.range_poly.comp (fst encUnary eventEnc)
  have hc := contains (fst natEncoding encNat) (snd natEncoding encNat)
  exact (length_list encNat).comp (filterWith hc hf hr)

theorem cross_poly : ComputableInPolyTime (fun p : Node × Prim.Pair => cross p.1 p.2)
    (encPair natEncoding Price.pairEnc) encBool := by
  have ha := fst natEncoding Price.pairEnc
  have he := snd natEncoding Price.pairEnc
  have hl := contains ha he.fst'
  have hr := contains ha he.snd'
  exact bool_or' (bool_and' hl (bool_not.comp hr)) (bool_and' hr (bool_not.comp hl))

theorem detects_poly :
    ComputableInPolyTime (fun p : (ℚ × Prim.Pair) × Event => detects p.1.1 p.1.2 p.2)
      (encPair (encPair encRat Price.pairEnc) eventEnc) encBool := by
  have hp := fst (encPair encRat Price.pairEnc) eventEnc
  have ha := snd (encPair encRat Price.pairEnc) eventEnc
  have hu := ha.snd'.snd'.fst'
  exact bool_and' (hp.fst'.beq ha.fst') (bool_or' (cross_poly.comp (hu.fst'.prod hp.snd'))
    (cross_poly.comp (hu.snd'.prod hp.snd')))

theorem classOf_poly :
    ComputableInPolyTime (fun p : Prim.Pair × Proposal => classOf p.1 p.2)
      (encPair Price.pairEnc proposalEnc) encNat := by
  have he := fst Price.pairEnc proposalEnc
  have hp := snd Price.pairEnc proposalEnc
  have hc := (ComputableInPolyTime.flatten encNat).comp hp.snd'
  have ha := between_poly.comp (hp.fst'.prod he)
  have hb := between_poly.comp ((hp.fst'.snd'.prod hc).prod he)
  exact ComputableInPolyTime.ite ha (const 0) (ComputableInPolyTime.ite hb (const 1) (const 2))

attribute [local irreducible] classOf detects liveSize

theorem mark_poly :
    ComputableInPolyTime (fun p : (ℕ × ℚ × Prim.Pair) × Event =>
      mark p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair markInput eventEnc) markEnc := by
  have hp := fst markInput eventEnc
  have ha := snd markInput eventEnc
  have ht := detects_poly.comp (hp.snd'.prod ha)
  have hs := liveSize_poly.comp (hp.fst'.prod ha)
  have hw := unary_to_binary.comp (unary_add' hs (const 1))
  have hk := classOf_poly.comp (hp.snd'.snd'.prod ha.snd'.snd')
  exact ComputableInPolyTime.ite ht (hw.prod hk) (const (0,0))

theorem highest_poly : ComputableInPolyTime highest marksEnc markEnc := by
  let r := fun _ : List Mark => fun a b : Mark => b.1 ≤ a.1
  have hr : ComputableInPolyTime (fun p : (List Mark × Mark) × Mark =>
      decide (r p.1.1 p.1.2 p.2)) (encCapturedComparison marksEnc markEnc) encBool := by
    have ha := (fst (encPair marksEnc markEnc) markEnc).snd'.fst'
    have hb := (snd (encPair marksEnc markEnc) markEnc).fst'
    exact binary_le' hb ha
  have hs := insertionSortWithInput (r := r) id' hr
  exact (ComputableInPolyTime.headD (encA := markEnc) (encL := marksEnc) (0,0)).comp hs

end Reservations.ShiftMachine
