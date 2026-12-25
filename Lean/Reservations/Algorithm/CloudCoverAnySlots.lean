import CloudCoverSlots

/-! A ticket array is allowed to list its split witnesses and
the columns in any order. Its printed receipts are matched up to
permutation, with separate addresses for all units. -/
namespace Reservations.Paper.DirectedLP
noncomputable section
open Finset Matrix Classical Cover Multi Purchase TSPGap
set_option maxHeartbeats 1600000
set_option maxRecDepth 7800
variable {n m : ℕ} {P I C : Type} [Fintype C] [Fintype I] [DecidableEq I]
  {a : C ≃ Fin m} {x : C → ℝ} {d : Dir I → ℕ} {z : List ℚ}
  {F : Offer n I P C} {take : Dir I ↪ Units x} {M : List Pair}


structure SameRule (w r : Rule) : Prop where
  labels : w.1 = r.1
  hits : ∀ p, p ∈ w.2 ↔ p ∈ r.2

theorem SameRule.emit {w r : Rule} (h : SameRule w r) (M : List Pair) :
    DirectedLP.emit M w = DirectedLP.emit M r := by
  simp only [DirectedLP.emit,h.labels,List.any_eq_true,h.hits]

structure ReadTickets (F : Offer n I P C) (a : C ≃ Fin m) (d : Dir I → ℕ)
    (label : Edge n → ℕ) (J : List Ticket) where
  row : C → Ticket
  all : J.Perm ((univ : Finset C).toList.map row)
  position : ∀ i, (row i).1 = (a i).val
  left : ∀ i, SameRule (row i).2.1 (ticketRule F a d label i false)
  right : ∀ i, SameRule (row i).2.2 (ticketRule F a d label i true)

namespace SelectionOrder

theorem rule_correct (hd : Function.Injective d) (label : Edge n → ℕ)
    {main : Dir I → Edge n} (buy : ∀ t, F.buy (take t).1 = .primary t (main t))
    (hm : M.Perm ((univ : Finset (Dir I)).toList.map fun t => (d t+1,(a (take t).1).val)))
    (i : C) (b : Bool) :
    emit M (ticketRule F a d label i b) = code label ((F.buy i).make main b) := by
  cases hi : F.buy i with
  | primary t e => cases b <;> simp [ticketRule,hi,emit,Buy.make,code]
  | extra e => cases b <;> simp [ticketRule,hi,emit,Buy.make,code]
  | auxiliary A =>
    have mem (j : C) : (d (A.direction b)+1,(a j).val) ∈ M ↔ (take (A.direction b)).1 = j := by
      simp [hm.mem_iff,hd.eq_iff,Fin.val_inj,a.injective.eq_iff]
    have side : (((univ : Finset C).filter (splitMatches F A b)).toList.map
        (fun j => (d (A.direction b)+1,(a j).val))).any (fun p => M.contains p) = true ↔
        A.side b (main (A.direction b)) = true := by
      simp [List.any_eq_true,mem,splitMatches,buy]
    simp only [ticketRule,hi,emit,side,Buy.make,Split.other,code]
    cases A.side b (main (A.direction b)) <;> rfl

theorem paid_correct (hd : Function.Injective d) (label : Edge n → ℕ)
    {main : Dir I → Edge n} (buy : ∀ t, F.buy (take t).1 = .primary t (main t))
    (hm : M.Perm ((univ : Finset (Dir I)).toList.map fun t => (d t+1,(a (take t).1).val)))
    {J : List Ticket} (H : ReadTickets F a d label J) :
    (paidSlots (z,M) J).Perm (records F a label (readCopies a z) main) := by
  apply (H.all.flatMap_right (issue (z,M))).trans
  simp only [List.flatMap_map,records]
  refine List.Perm.flatMap_left _ fun i _ => ?_
  simp only [Function.comp_def,issue,H.position,repeats_eq,(H.left i).emit,(H.right i).emit,
    rule_correct hd label buy hm,readCopies]
  exact List.Perm.refl _

end SelectionOrder
end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.SelectionOrder.paid_correct
