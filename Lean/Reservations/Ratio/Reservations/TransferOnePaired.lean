import Reservations.TransferOnePlanes
import Reservations.PrimaryLocalOnce

/-!
# The single residual above the upper donor's mark

The preliminary event lies inside the counted fourteen cells. An
owned residual receives the third strict reduction, leaving 1664.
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

variable (reg : D.Regular) (hh : D.Distinct) (hz : Z j = .single q)
    (once : ¬twice D (row q)) (hi : D.height (D.mark q.k) < D.ht q.i)
    (pair : D.mark q.k + D.mark q.i = D.value M d)

include reg hh hz once hi pair
theorem accepted (x : Mask A) (s : J → Bool) (act : x (D.mark j) = 0)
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
  let B : RowPair D (row q) := ⟨q.i,M,!q.b,d,Third.below reg hh q hi pair,Third.eq_pair q pair⟩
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
    change strictCover (x (D.value q.i (!q.b))) (x (D.mark q.i)) (x (D.mark M))
      (decide (s q.i = !q.b)) (decide (s M = d)) = true
    rw [← D.mark_partner,map_add,flip_flag]
    exact h
  have same := W.unique_single hh once B
  rw [same] at g
  obtain ⟨_,a,b,sg,_⟩ := g
  refine .inr ⟨a,b,?_⟩
  change evenSigns q.k q.i M (!q.c) (!q.b) d s at sg
  unfold evenSigns at sg
  rw [flip_flag,flip_flag] at sg
  exact parity₁ _ _ _ sg

theorem pre_bound : preCount Z q ≤ 1792 := by
  rw [preCount,chargeMean,← mul_assoc]
  let f : Draw J A := fun x s => (hit (observe (rows q M d) x) (signs q M d s) : ℝ)
  have e : D.mean f = 14/256 := mean hh (Third.below reg hh q hi pair) reg d
  refine le_trans (mul_le_mul_of_nonneg_left (D.mean_mono (g:=f) ?_) (by norm_num)) ?_
  · intro x s
    have nn : 0 ≤ f x s := by unfold f;positivity
    by_cases a : x (D.mark j) = 0
    · by_cases v : preliminary Z q x s
      · simp only [miss,ind_oneP a,ind_oneP v,f,accepted reg hh hz once hi pair x s a v,
          Nat.cast_one,one_mul,le_refl]
      rw [ind_zeroP v,mul_zero]
      exact nn
    rw [miss,ind_zeroP a,zero_mul]
    exact nn
  rw [e]
  norm_num

end OnePaired

namespace TwoFlows
theorem one_paired (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
    (hz : Z j = .single q) (rep : D.Represented (row q))
    (once : ¬twice D (row q)) (hi : D.height (D.mark q.k) < D.ht q.i) : OneRecord Z q := by
  obtain ⟨M,d,pair⟩ := high_paired q reg hh hi rep
  intro owner
  constructor
  · rw [remainingCount,ite_eq_left owner,thirdSaving,ite_eq_left (And.intro hi owner),
      threshold,ite_eq_left hi]
    norm_num
    linarith only [OnePaired.pre_bound reg hh hz once hi pair]
  intro lt
  exact (hi.not_gt lt).elim

end TwoFlows
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.TwoFlows.one_paired
