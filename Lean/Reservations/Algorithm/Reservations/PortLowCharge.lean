import Reservations.DonorDoublePort
import Reservations.TransferOnePairedLow
import Reservations.PrimaryLocalMateCount

/-!
# A direct incidence charge when the lower slot lies below the top of the upper mark

For the represented edge between partners, allow a positive lower sign at
one endpoint to pay the live event when the upper mark is zero. The event
is priced together with the preliminary union, even when the corresponding
active triple is funded and so is missing from that union.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.PartnerCharge
open Finset Parity LocalBits Classical Isolated UpperPanel FixedShares SharedBits
set_option maxHeartbeats 3800000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k i M : J} {d b : Bool} {Z : D.Family} {q : D.SinglePair j}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct) (hz : Z j = .single q)
    (low : D.ht q.i < D.height (D.mark q.k))
    (pair : D.mark q.k + D.mark q.i = D.value M d)

def extra (Z : D.Family) (q : D.SinglePair j) (x : Mask A) (s : J → Bool) : Prop :=
  ¬(Z j).protectedAt x s ∧ x (D.mark q.k) = 0 ∧ x (D.mark q.i) = 0 ∧
  s q.i = q.b ∧ s q.k = !q.c ∧
  ∃ i b, D.mark q.k + D.mark q.i = D.value i b ∧ x (D.mark i) = 0 ∧ s i = b

def unionAt (Z : D.Family) (q : D.SinglePair j) (x : Mask A) (s : J → Bool) :=
  preliminary Z q x s ∨ extra Z q x s

theorem active (h : unionAt Z q x s) : x (D.mark q.k) = 0 :=
  h.elim (active_test Z q) fun a => a.2.1

include hh pair in
theorem extra_at (h : extra Z q x s) : x (D.mark M) = 0 ∧ s M = d := by
  obtain ⟨i,b,eq,m,t⟩ := h.2.2.2.2.2
  obtain ⟨rfl,rfl⟩ := value_inj hh (pair.symm.trans eq)
  exact ⟨m,t⟩

include reg hh hz low pair
theorem single_hit (once : ¬twice D (row q)) (act : x (D.mark j) = 0)
    (h : unionAt Z q x s) :
    OnePaired.hit (observe (OnePaired.rows q M d) x) (OnePaired.signs q M d s) = 1 := by
  rcases h with pre|h
  · exact OnePaired.accepted_low reg hh hz once low pair x s act pre
  have xp : x (D.value q.k q.c) = x (D.value q.i q.b) := by
    rw [q.pair,map_add] at act
    exact add_left_cancel (act.trans (double_zero _).symm)
  have t := extra_at hh pair h
  unfold OnePaired.hit
  apply ite_eq_left
  refine ⟨act,?_,?_,.inr ⟨h.2.2.1,t.1,?_⟩⟩
  · change x (D.value M d) = x (D.mark q.i)
    rw [← pair,map_add,h.2.1,zero_add]
  · intro c
    have f := h.1
    rw [hz] at f
    exact f (owner_paid q x s xp rfl h.2.1 c)
  have e : evenSigns q.k q.i M (!q.c) (!q.b) d s := by
    have no : s q.i ≠ !q.b := by rw [h.2.2.2.1]; cases q.b <;> decide
    simp only [evenSigns,no,h.2.2.2.2.1,t.2,decide_false,decide_true,pop]
    decide
  unfold evenSigns at e
  rw [flip_flag,flip_flag] at e
  exact parity₁ _ _ _ e

theorem single_bound (once : ¬twice D (row q)) :
    counted D j (unionAt Z q) ≤ 1792 := by
  rw [counted,chargeMean,← mul_assoc]
  let f : Draw J A := fun x s =>
    (OnePaired.hit (observe (OnePaired.rows q M d) x) (OnePaired.signs q M d s) : ℝ)
  have top := OnePaired.low_top reg hh low pair
  have e : D.mean f = 14/256 := OnePaired.mean_low hh (low.trans_eq top.symm)
    (top.trans_lt (top_le reg hh q.k)) reg d
  refine le_trans (mul_le_mul_of_nonneg_left (D.mean_mono (g:=f) ?_) (by norm_num)) ?_
  · intro x s
    have nn : 0 ≤ f x s := by unfold f;positivity
    by_cases a : x (D.mark j) = 0
    · by_cases v : unionAt Z q x s
      · simp only [miss,ind_oneP a,ind_oneP v,f,single_hit reg hh hz low pair once a v,
          Nat.cast_one,one_mul,le_refl]
      rw [ind_zeroP v,mul_zero]
      exact nn
    rw [miss,ind_zeroP a,zero_mul]
    exact nn
  rw [e]
  norm_num

end Reservations.Selection.System.Transfer.PartnerCharge
#print axioms Reservations.Selection.System.Transfer.PartnerCharge.single_bound
