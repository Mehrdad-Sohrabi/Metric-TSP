import CloudCoverBoardTime

/-! Polynomial-time compiler for a list of projected network frames. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList

theorem cell_time :
    ComputableInPolyTime (fun p : (Frame × ℕ) × ℕ => cell p.1.1 p.1.2 p.2)
      doubleEnc rowsCode := by
  have hf := (fst singleEnc encNat).fst'
  have hi := (fst singleEnc encNat).snd'
  have hj := snd singleEnc encNat
  have key := fst (encPair pairEnc encBool) arcEnc
  have item := snd (encPair pairEnc encBool) arcEnc
  have cond := bool_and' (beq item.snd' key.fst') key.snd'
  have collect := ComputableInPolyTime.ite cond (one_addr item.fst') (const [])
  have hoff := bool_not.comp (beq hi hf.snd'.fst')
  have terms := flatMapWith collect ((hj.prod hi).prod hoff) hf.fst'.snd'.snd'
  have single := one_addr slot_time
  exact sparse_pair ((const []).prod (single.prod (const 0)))
    (single.prod (terms.prod cap_time))

theorem source_time :
    ComputableInPolyTime (fun p : Frame × ℕ => source p.1 p.2)
      singleEnc sparseEnc := by
  have hf := fst frameEnc encNat
  have hi := snd frameEnc encNat
  have key := fst pairEnc arcEnc
  have item := snd pairEnc arcEnc
  have collect := ComputableInPolyTime.ite (beq item.snd' key) (one_addr item.fst') (const [])
  have terms := flatMapWith collect (hi.prod (const 0)) hf.fst'.snd'.snd'
  have hb := b_time.comp hf
  have load := intBin_add' hb (ComputableInPolyTime.ite (beq hi hf.snd'.fst') hb (const 0))
  exact line_time.prod (terms.prod load)

theorem sink_time :
    ComputableInPolyTime (fun p : Frame × ℕ => sink p.1 p.2)
      singleEnc sparseEnc := by
  have hf := fst frameEnc encNat
  have hj := snd frameEnc encNat
  have hb := b_time.comp hf
  have load := intBin_add' hb (ComputableInPolyTime.ite (beq hf.snd'.snd'.fst' hj) hb (const 0))
  exact column_time.prod ((const []).prod load)

theorem frame_time : ComputableInPolyTime frame frameEnc rowsCode := by
  have ids := (id' (encIn:=frameEnc)).fst'.fst'
  have block := flatMapWith cell_time id' (fst frameEnc encNat).fst'.fst'
  have cells := flatMapWith block id' ids
  have row := mapWith source_time id' ids
  have col := mapWith sink_time id' ids
  have bounds := sparse_pair (entire_time.prod ((const []).prod volume_time))
    ((const []).prod (entire_time.prod (intBin_neg.comp volume_time)))
  exact sparse_append (sparse_append (sparse_append cells row) col) bounds

theorem build_time : ComputableInPolyTime build sketchEnc rowsCode := by
  have hc := fst circuitEnc (encList frameEnc)
  have hf := snd circuitEnc (encList frameEnc)
  have blocks := flatMapWith (frame_time.comp (snd encBool frameEnc)) (const true) hf
  exact sparse_append (initial_poly.comp hc) blocks

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.build_time
