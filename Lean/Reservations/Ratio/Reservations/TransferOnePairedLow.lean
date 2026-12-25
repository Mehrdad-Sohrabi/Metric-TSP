import Reservations.TransferOnePaired

/-!
# The paired single residual below the upper donor's mark

Reversing the two summands preserves the strict-event test. The
same fourteen cells give a count of 1792 in this order.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table UpperPanel Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j y M : J} {d : Bool} {Z : D.Family} {q : D.SinglePair j}

namespace OnePaired

section
variable (hh : D.Distinct) (low : D.ht q.i < D.ht M) (up : D.ht M < D.ht q.k)

include low up hh in
theorem fresh_low (d : Bool) : D.Fresh (rows q M d) := by
  apply D.adjoin_fresh (D.pair_fresh hh (show q.i ≠ M from fun h => low.ne (congrArg D.ht h)) q.b d)
    (D.repr_top _ _ q.earlier (q.pair.trans (add_comm _ _))) (D.bound q.k)
  intro i
  fin_cases i
  · exact value_below_of_lt _ q.earlier
  · exact fun _ t => D.mark_lower _ _ (q.earlier.le.trans t)
  · exact value_below_of_lt _ up
  exact fun _ t => D.mark_lower _ _ (up.le.trans t)

include low up in
theorem distinct_low : Function.Injective (ids q M) := by
  intro i k h
  have a := congrArg D.ht h
  have b := q.earlier
  fin_cases i <;> fin_cases k <;> simp [ids] at a ⊢ <;> omega

include low up hh in
theorem mean_low (reg : D.Regular) (d : Bool) :
    D.mean (fun x s => (hit (observe (rows q M d) x) (signs q M d s) : ℝ)) = 14/256 := by
  let f : Trace → Flips → ℝ := fun x s => hit x s
  have eq := D.oriented_table reg.complete (fresh_low hh low up d) (ids q M) (distinct_low low up) (flags q d) f
  have tally_eq : tally f = 14 := by
    rw [show tally f = ((∑ x : Trace, ∑ s : Flips, hit x s : ℕ) : ℝ) from by
      simp only [tally,f,Nat.cast_sum]
      refine sum_congr (by ext i; simp) fun x _ => ?_
      exact sum_congr (by ext i; simp) (fun _ _ => rfl),recorded]
    norm_num
  rw [tally_eq] at eq
  norm_num at eq ⊢
  exact eq

end
variable (reg : D.Regular) (hh : D.Distinct) (hz : Z j = .single q)
    (once : ¬twice D (row q)) (hi : D.ht q.i < D.height (D.mark q.k))
    (pair : D.mark q.k + D.mark q.i = D.value M d)

include reg hh hi pair in
theorem low_top : D.ht M = D.height (D.mark q.k) := by
  have h : D.mark q.k = D.mark q.i + D.value M d := by rw [← pair,add_comm (D.mark q.k),←add_assoc,double_zero,zero_add]
  exact strict_top reg hh h ((top_le reg hh q.i).trans hi)

theorem strict_flip : ∀ u h k : F, ∀ a b : Bool,
    strictCover u h k a b = strictCover u k h b a := by decide +kernel

include reg hh hz once hi pair
theorem accepted_low (x : Mask A) (s : J → Bool) (act : x (D.mark j) = 0)
    (ev : preliminary Z q x s) :
    hit (observe (rows q M d) x) (signs q M d s) = 1 := by
  have active := active_test Z q ev
  have xp : x (D.value q.k q.c) = x (D.value q.i q.b) := by
    rw [q.pair,map_add] at act
    exact add_left_cancel (act.trans (double_zero _).symm)
  unfold hit
  apply ite_eq_left
  refine ⟨act,?_,?_,?_⟩
  · change x (D.value M d) = x (D.mark q.i)
    rw [← pair,map_add,active,zero_add]
  · intro h
    have off := ev.1
    rw [hz] at off
    exact off (owner_paid q x s xp rfl active h)
  let B : RowPair D (row q) := ⟨M,q.i,d,!q.b,hi.trans_eq (low_top reg hh hi pair).symm,
    (Third.eq_pair q pair).trans (add_comm _ _)⟩
  rcases ev.2 with cut|⟨W,g⟩
  · obtain ⟨⟨mk,slot,coin⟩,y,ey,off⟩ := cut
    have a : x (D.value q.i q.b) = 0 := by
      rw [← xp,active_bit q.c (!q.c) mk]
      exact slot
    have n : decide (s q.k = q.c) = false := by
      rw [coin]
      cases q.c <;> decide
    refine .inl ⟨a,n,?_⟩
    intro h
    have zero : x (row q) = 0 := by rw [row,map_add,active,a,zero_add]
    apply off
    apply strict_paid hh Z B once ey.symm x s zero
    change strictCover (x (D.value M d)) (x (D.mark M)) (x (D.mark q.i))
      (decide (s M = d)) (decide (s q.i = !q.b)) = true
    have flag : x (D.value M d) = x (D.value q.i (!q.b)) := by
      rw [Third.eq_pair q pair,map_add] at zero
      exact add_left_cancel (zero.trans (double_zero _).symm)
    rw [strict_flip,flag,← D.mark_partner,map_add,flip_flag]
    exact h
  have same := W.unique_single hh once B
  rw [same] at g
  obtain ⟨_,a,b,sg,_⟩ := g
  refine .inr ⟨b,a,?_⟩
  change evenSigns q.k M q.i (!q.c) d (!q.b) s at sg
  unfold evenSigns at sg
  rw [flip_flag,flip_flag,add_right_comm] at sg
  exact parity₁ _ _ _ sg

theorem pre_bound_low : preCount Z q ≤ 1792 := by
  rw [preCount,chargeMean,← mul_assoc]
  let f : Draw J A := fun x s => (hit (observe (rows q M d) x) (signs q M d s) : ℝ)
  have e : D.mean f = 14/256 := mean_low hh (hi.trans_eq (low_top reg hh hi pair).symm)
    ((low_top reg hh hi pair).trans_lt (top_le reg hh q.k)) reg d
  refine le_trans (mul_le_mul_of_nonneg_left (D.mean_mono (g:=f) ?_) (by norm_num)) ?_
  · intro x s
    have nn : 0 ≤ f x s := by unfold f;positivity
    by_cases a : x (D.mark j) = 0
    · by_cases v : preliminary Z q x s
      · simp only [miss,ind_oneP a,ind_oneP v,f,accepted_low reg hh hz once hi pair x s a v,
          Nat.cast_one,one_mul,le_refl]
      rw [ind_zeroP v,mul_zero]
      exact nn
    rw [miss,ind_zeroP a,zero_mul]
    exact nn
  rw [e]
  norm_num

end OnePaired


namespace TwoFlows
theorem one_paired_low (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
    (hz : Z j = .single q) (_rep : D.Represented (row q))
    (once : ¬twice D (row q)) (lo : D.ht q.i < D.height (D.mark q.k))
    (pair : paired q) : OneRecord Z q := by
  intro owner
  refine ⟨?_,fun _ no => (no pair).elim⟩
  obtain ⟨M,d,e⟩ := pair
  rw [threshold,ite_eq_right lo.not_gt,ite_eq_left (Or.inl lo)]
  norm_num
  exact UpperPanel.remaining_pre.trans (OnePaired.pre_bound_low reg hh hz once lo e)

end TwoFlows
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.TwoFlows.one_paired_low
