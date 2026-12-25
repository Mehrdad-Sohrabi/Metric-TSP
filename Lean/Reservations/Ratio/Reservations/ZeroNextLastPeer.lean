import Reservations.ZeroNextLastRate
/-!
# §13. The other singleton next to an expensive last-shift incidence

The upper mark equals u′+h_c. On a singleton at u the two bits of
u vanish. A live event at the upper arm must therefore have a
nonzero upper mark, giving price at most two.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {p q d : Bool}


theorem Contact.last_two (K : Contact Z j M p k) (reg : D.Regular) (hh : D.Distinct)
    (ex : TopExclusion D) (z : zeroOwner D j) (ne : K.q.i ≠ K.slot)
    (eq : D.mark M = D.value K.slot (!K.bit) + D.mark K.q.i) :
    cost Z j k (K.slot,K.bit) ≤ 2 := by
  have a := K.at_edge reg hh z
  have no := ex _ K.q _ _ _ K.edge.2 K.edge.1.le
  have low := a.earlier.trans (D.lower_top a.1 (D.mark_lower j))
  change 32 * (2 * D.mean (fun x s => ind (live Z j k K.slot K.bit x s))) ≤ _
  rw [←mul_assoc,show (32:ℝ)*2=64 by norm_num]
  apply charged_nonzero (M:=M) reg hh low _ (fun _ _ hit => hit.2.1)
  intro x s hit m
  have unpaid : ¬(Z k).protectedAt x s := fun pay => hit.2.2.2 (.inl pay)
  rw [K.prof] at unpaid
  have off := (live_uncovered z hit).2
  have quiet := Isolated.eligible_of_pair a no hit.swap.2.1 unpaid (fun g => off (.inl g))
  have ok := Rebate.ruled_out a ne quiet (fun t => off (.inr t))
  have mate : x (D.value K.slot (!K.bit)) = 0 := by
    rw [←D.mark_partner,map_add,quiet.2.1,quiet.2.2.1,zero_add]
  have tag : x (D.mark K.q.k) = 0 := by rw [K.tag,m]
  rw [eq,map_add,mate,zero_add] at m
  exact ok.2 ⟨tag,m⟩

theorem last_top_mark {B : Arm D j M p} (s : lastShift B) :
    D.mark M = D.value B.u (!B.a) + D.mark B.t := by
  have e := congrArg (· + remRow D j M (!p)) B.eq
  rw [rem_sum] at e
  unfold lastShift at s
  rw [e,s,add_add_add_comm,D.mark_partner,D.partner]

theorem last_peer (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (h : Higher D j M p) {B : Arm D j M p} (s : lastShift B)
    (one : ¬twice D (remRow D j M p)) (K : Contact Z j M p k)
    (other : (K.slot,K.bit) ≠ lowerSlot B) : cost Z j k (K.slot,K.bit) ≤ 2 := by
  have a := K.at_edge reg hh h.owner
  have side : remRow D j M p = D.value K.q.i K.q.b + D.value K.slot K.bit :=
    Rebate.side_label a K.tag K.side
  by_cases e : K.q.i = K.slot
  · rw [e] at side
    exact partner_price reg hh Z h.owner h.top (a.earlier.trans_eq (congrArg D.ht K.tag)) side
  obtain ⟨L,lr⟩ := pair_order e side
  rw [L.unique_single hh one B] at lr
  rcases lr with o|o
  · exact (other (Prod.ext o.2.1.symm o.2.2.2.symm)).elim
  apply K.last_two reg hh ex h.owner e
  rw [last_top_mark s,o.1,o.2.1,o.2.2.1]

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.last_peer
