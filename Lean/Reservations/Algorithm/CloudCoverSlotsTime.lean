import CloudCoverSelectTime
import CloudCoverSlots

/-! Running time for emitting the labels of the purchased units. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

abbrev ruleEnc := encPair pairEnc (encList pairEnc)
abbrev ticketEnc := encPair encNat (encPair ruleEnc ruleEnc)
abbrev receiptEnc := encPair pairEnc pairEnc
abbrev purchaseEnc := encPair queryEnc (encList ticketEnc)

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList

theorem emit_time :
    ComputableInPolyTime (fun p : List Pair × Rule => emit p.1 p.2)
      (encPair (encList pairEnc) ruleEnc) encNat := by
  have hs := fst (encList pairEnc) ruleEnc
  have hr := snd (encList pairEnc) ruleEnc
  have htest := contains (fst (encList pairEnc) pairEnc) (snd (encList pairEnc) pairEnc)
  exact ComputableInPolyTime.ite (anyWith htest hs hr.snd') hr.fst'.fst' hr.fst'.snd'

theorem repeats_time : ComputableInPolyTime repeats encRat addrEnc := by
  exact ComputableInPolyTime.ite is_zero_time (const [])
    (ComputableInPolyTime.ite is_one_time (const [0]) (const [0,1]))

theorem issue_time :
    ComputableInPolyTime (fun p : Selection × Ticket => issue p.1 p.2)
      (encPair assignmentEnc ticketEnc) (encList receiptEnc) := by
  have hs := fst assignmentEnc ticketEnc
  have hj := snd assignmentEnc ticketEnc
  have left := emit_time.comp (hs.snd'.prod hj.snd'.fst')
  have right := emit_time.comp (hs.snd'.prod hj.snd'.snd')
  have hr := repeats_time.comp (lookup_time.comp (hs.fst'.prod hj.fst'))
  let ev := encPair encNat pairEnc
  have hv := fst ev encNat
  have hk := snd ev encNat
  exact mapWith ((hv.fst'.prod hk).prod hv.snd') (hj.fst'.prod (left.prod right)) hr

attribute [local irreducible] active chosen assignments expand cover book issue emit repeats

theorem purchase_time {solve : Solver} (h : ComputableInPolyTime solve solverEnc ratListEnc) :
    ComputableInPolyTime (purchase solve) purchaseEnc
      (encPair (encList pairEnc) (encList receiptEnc)) := by
  unfold purchase paidSlots
  have hs := (book_time h).comp (fst queryEnc (encList ticketEnc))
  exact hs.snd'.prod (flatMapWith issue_time hs (snd queryEnc (encList ticketEnc)))

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.purchase_time
