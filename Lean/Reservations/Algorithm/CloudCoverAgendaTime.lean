import CloudCoverAgenda
import CloudCoverConsole

/-! Runtime bound for expansion of the compact network list. Loops
range over explicitly present children, never over a binary label. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

abbrev profileEnc := encPair addrEnc (encPair (encList pairEnc) (encList arcEnc))
abbrev nodeEnc := encPair encNat profileEnc
abbrev scheduleEnc := encPair circuitEnc (encList nodeEnc)
abbrev keyEnc := encPair encNat (encPair pairEnc pairEnc)
abbrev rosterEnc := encPair encUnary (encList keyEnc)
abbrev requestEnc := encPair scheduleEnc ratListEnc

private def index {α : Type} [DecidableEq α] (L : List α) (p : α) := L.idxOf p

private theorem index_eq (L : List Key) (p : Key) : index L p = L.idxOf p := by
  unfold index
  induction L with
  | nil => rfl
  | cons a l ih => simp only [List.idxOf_cons,beq_iff_eq,ih]

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList

theorem position_time :
    ComputableInPolyTime (fun p : Roster × Key => position p.1 p.2)
      (encPair rosterEnc keyEnc) encNat := by
  have hr := fst rosterEnc keyEnc
  have hk := snd rosterEnc keyEnc
  have hi : ComputableInPolyTime (fun p : Roster × Key => p.1.2.idxOf p.2)
      (encPair rosterEnc keyEnc) encUnary :=
    (idxOfWithInput hr.snd' hk).of_enc_eq fun p => congrArg encUnary (index_eq _ _).symm
  exact unary_to_binary.comp (unary_add' hr.fst' hi)

theorem keysAt_time : ComputableInPolyTime keysAt nodeEnc (encList keyEnc) := by
  let ew := encPair nodeEnc encNat
  let et := encPair ew encNat
  let ei := encPair et encNat
  have hp := fst ei encNat
  have hj := snd ei encNat
  have key := hp.fst'.fst'.fst'.fst'.prod
    ((hp.fst'.fst'.snd'.prod hp.fst'.snd').prod (hp.snd'.prod hj))
  have base := (id' (encIn:=nodeEnc)).snd'.fst'
  have li := base.comp (fst et encNat).fst'.fst'
  have lt := base.comp (fst ew encNat).fst'
  have lw := base.comp (fst nodeEnc encNat)
  have row := mapWith key id' li
  have block := flatMapWith row id' lt
  have walls := flatMapWith block id' lw
  exact flatMapWith walls id' ((cons encNat).comp ((const 0).prod base))

theorem keys_time : ComputableInPolyTime keys (encList nodeEnc) (encList keyEnc) :=
  flatMapWith (keysAt_time.comp (snd encBool nodeEnc)) (const true) id'

theorem stamp_time :
    ComputableInPolyTime
      (fun p : ((Roster × Node) × ℕ) × ℕ => stamp p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair rosterEnc nodeEnc) encNat) encNat) frameEnc := by
  let en := encPair rosterEnc nodeEnc
  let ew := encPair en encNat
  let et := encPair ew encNat
  let ei := encPair et encNat
  have hp := fst ei encNat
  have hj := snd ei encNat
  have hpair := hp.snd'.prod hj
  have hx := hp.fst'.fst'.fst'
  have key := hx.snd'.fst'.prod ((hp.fst'.fst'.snd'.prod hp.fst'.snd').prod hpair)
  have put := hpair.prod (position_time.comp (hx.fst'.prod key))
  have hw := fst ew encNat
  have ht := snd ew encNat
  have hprof := hw.fst'.snd'.snd'
  have row := mapWith put id' (hprof.fst'.comp (fst et encNat))
  have block := flatMapWith row id' hprof.fst'
  exact hprof.prod (hw.snd'.prod (ht.prod block))

theorem roll_time :
    ComputableInPolyTime (fun p : Roster × Node => roll p.1 p.2)
      (encPair rosterEnc nodeEnc) (encList frameEnc) := by
  have base := (snd rosterEnc nodeEnc).snd'.fst'
  have row := mapWith stamp_time id' (base.comp (fst (encPair rosterEnc nodeEnc) encNat))
  exact flatMapWith row id' ((cons encNat).comp ((const 0).prod base))

theorem prepare_time : ComputableInPolyTime prepare requestEnc inputEnc := by
  have hp := fst scheduleEnc ratListEnc
  have hx := snd scheduleEnc ratListEnc
  have hk := keys_time.comp hp.snd'
  have hm := (length_list encRat).comp hx
  have hn := unary_add' hm ((length_list keyEnc).comp hk)
  have hf := flatMapWith roll_time (hm.prod hk) hp.snd'
  exact hn.prod ((hp.fst'.prod hf).prod hx)

theorem compute_time {solve : Solver} (h : ComputableInPolyTime solve solverEnc ratListEnc) :
    ComputableInPolyTime (compute solve) requestEnc ratListEnc :=
  (run_time h).comp prepare_time

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.compute_time
