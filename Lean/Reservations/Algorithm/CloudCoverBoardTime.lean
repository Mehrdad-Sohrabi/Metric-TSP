import CloudCoverBoard
import CloudCoverTime

/-! Polynomial time for name lookup and capacity determination. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

abbrev pairEnc := encPair encNat encNat
abbrev arcEnc := encPair encNat pairEnc
abbrev entryEnc := encPair pairEnc encNat
abbrev frameEnc := encPair (encPair addrEnc (encPair (encList pairEnc) (encList arcEnc)))
  (encPair encNat (encPair encNat (encList entryEnc)))
abbrev circuitEnc := encPair (encList pairEnc) addrEnc
abbrev sketchEnc := encPair circuitEnc (encList frameEnc)
abbrev rowsCode := encList sparseEnc
abbrev singleEnc := encPair frameEnc encNat
abbrev doubleEnc := encPair singleEnc encNat

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList

theorem one_addr {α : Type} {e : α ↪ List Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k e encNat) :
    ComputableInPolyTime (fun p => [k p]) e addrEnc :=
  (cons encNat).comp (hk.prod (const []))

theorem sparse_pair {α : Type} {e : α ↪ List Bool} {k l : α → Sparse}
    (hk : ComputableInPolyTime k e sparseEnc) (hl : ComputableInPolyTime l e sparseEnc) :
    ComputableInPolyTime (fun p => [k p, l p]) e rowsCode :=
  (cons sparseEnc).comp (hk.prod ((cons sparseEnc).comp (hl.prod (const []))))

theorem sparse_append {α : Type} {e : α ↪ List Bool} {L M : α → List Sparse}
    (hL : ComputableInPolyTime L e rowsCode) (hM : ComputableInPolyTime M e rowsCode) :
    ComputableInPolyTime (fun p => L p ++ M p) e rowsCode :=
  (listAppend sparseEnc).comp (hL.prod hM)

theorem initial_poly : ComputableInPolyTime initial circuitEnc rowsCode := by
  have h := fst (encList pairEnc) addrEnc
  have hd := snd (encList pairEnc) addrEnc
  have he := fst encNat encNat
  have hneg := (const (encIn:=pairEnc) (encOut:=addrEnc) []).prod
    ((one_addr he).prod (const (encOut:=encIntBin) 0))
  have ht := fst encNat pairEnc
  have ha := snd encNat pairEnc
  have hv := ComputableInPolyTime.ite (beq ha.snd' ht) (one_addr ha.fst') (const [])
  have rows := flatMapWith hv (snd (encList pairEnc) encNat) (fst (encList pairEnc) encNat)
  have hr := (const (encOut:=addrEnc) []).prod (rows.prod (const (encOut:=encIntBin) (-1)))
  exact sparse_append ((ComputableInPolyTime.map hneg).comp h) (mapWith hr h hd)

theorem slot_time :
    ComputableInPolyTime (fun p : (Frame × ℕ) × ℕ => findSlot p.1.1 p.1.2 p.2)
      doubleEnc encNat := by
  have hf := fst singleEnc encNat
  have hj := snd singleEnc encNat
  have eq := beq (snd pairEnc entryEnc).fst' (fst pairEnc entryEnc)
  have hl := filterWith eq (hf.snd'.prod hj) hf.fst'.snd'.snd'.snd'
  have hv := (ComputableInPolyTime.map (snd pairEnc encNat)).comp hl
  exact listGetDWithInput hv (const 0) 0

theorem line_time :
    ComputableInPolyTime (fun p : Frame × ℕ => line p.1 p.2)
      singleEnc addrEnc :=
  mapWith slot_time id' (fst frameEnc encNat).fst'.fst'

theorem column_time :
    ComputableInPolyTime (fun p : Frame × ℕ => column p.1 p.2)
      singleEnc addrEnc := by
  have hf := fst singleEnc encNat
  have hi := snd singleEnc encNat
  have hs := slot_time.comp ((hf.fst'.prod hi).prod hf.snd')
  exact mapWith hs id' (fst frameEnc encNat).fst'.fst'

theorem entire_time : ComputableInPolyTime entire frameEnc addrEnc :=
  flatMapWith line_time id' (id' (encIn:=frameEnc)).fst'.fst'

theorem b_time : ComputableInPolyTime b frameEnc encIntBin :=
  ComputableInPolyTime.ite (beq (id' (encIn:=frameEnc)).snd'.fst' (const 0)) (const 2) (const 1)

theorem volume_time : ComputableInPolyTime volume frameEnc encIntBin := by
  have hn := (length_list encNat).comp (id' (encIn:=frameEnc)).fst'.fst'
  have hk := intBin_natCast.comp (unary_to_binary.comp hn)
  exact intBin_add' (intBin_mul' hk b_time) b_time

theorem cap_time :
    ComputableInPolyTime (fun p : (Frame × ℕ) × ℕ => cap p.1.1 p.1.2 p.2)
      doubleEnc encIntBin := by
  have hf := (fst singleEnc encNat).fst'
  have hi := (fst singleEnc encNat).snd'
  have hj := snd singleEnc encNat
  have hc := contains hf.fst'.snd'.fst' (hj.prod hi)
  have hoff := bool_not.comp (beq hi hf.snd'.fst')
  have hb := b_time.comp hf
  have plus := ComputableInPolyTime.ite (bool_and' hc hoff) hb (const 0)
  have diag := ComputableInPolyTime.ite (beq hi hj) (intBin_mul' (const 2) hb) (const 0)
  exact intBin_add' plus diag

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.cap_time
