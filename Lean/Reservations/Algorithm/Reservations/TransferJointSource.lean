import Reservations.TransferJointMean

/-!
# Pointwise realization of the paired panel estimate

A covered donor supplies its guaranteed tokens directly. Where
both token counts vanish the two reimbursements pay a full unit
on the positive paired-slot event.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Joint
open Finset Parity LocalBits Signed Signed.Table Classical
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j k : J} {q : D.SinglePair j} {x : Mask A} {s : J → Bool}
    [Fintype J] {Z : D.Family} {w : OwnerPlan Z}

def key (p : D.SinglePair k) (x : Mask A) (s : J → Bool) :=
  10 * D.symbol x s p.i p.b + D.symbol x s p.k p.c

theorem token_paid (hw : NeedsReadable w) {b : Bool} (p : D.SinglePair k)
    (hp : Z k = .single p) (hpc : ¬D.pairedChild k) (lt : D.ht k < D.ht j)
    (act : x (D.mark k) = 0) (neg : s k ≠ b) :
    (token (key p x s) : ℝ) ≤ 2 * w.src j k b x s ∧
    (token (key p x s) = 0 → ¬(Z k).protectedAt x s) := by
  have eq : x (D.value p.i p.b) = x (D.value p.k p.c) := by
    have h := act
    rw [p.pair,map_add] at h
    exact add_right_cancel (h.trans (double_zero _).symm)
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (table_src hw lt act neg) (by norm_num))
    have code : (Profile.single p).code = .l100 := by simp [Profile.code,hpc]
    simp only [hp,Profile.read,singlePanel,act,code,key]
    exact token_bound _ _ _
  rw [hp,Profile.protectedAt,code_single p hpc,single_key,key]
  unfold symbol
  rw [eq]
  exact token_zero _ _ _ _ _

namespace Frame
variable (g : Frame q) (reg : D.Regular) (hh : D.Distinct)

theorem read_keys (s : J → Bool) (ak : x (D.mark q.k) = 0) (ai : x (D.mark q.i) = 0) :
    g.score x s = amount (key g.p x s) (key g.r x s) (x g.T) (decide (s g.M = g.d)) := by
  have c : x (D.value g.p.k g.p.c) = x g.c := by
    rw [g.p.pair,map_add] at ak
    exact add_left_cancel (ak.trans (double_zero _).symm)
  have z : x (D.value g.r.k g.r.c) = x g.z := by
    rw [g.r.pair,map_add] at ai
    exact add_left_cancel (ai.trans (double_zero _).symm)
  have top : x (D.mark g.p.k) = x g.c + x g.z := by
    rw [g.sum,map_add,map_add,g.slot_zero x ak ai,add_zero]
  have bit : decide (s g.r.k = g.r.c) = !decide (s g.p.k = g.p.c) := by
    rw [g.same,g.other]
    cases g.p.c <;> cases s g.p.k <;> decide
  unfold score step key symbol
  rw [c,z,top,bit,g.same,top]
  rfl

variable (hw : NeedsReadable w) (ex : TopExclusion D) (pairs : PairFunding w)
    (tie : level D q.k = level D q.i)
    (hp : Z q.k = .single g.p) (hr : Z q.i = .single g.r)
include reg hh hw ex pairs hp hr tie

theorem realize (ak : x (D.mark q.k) = 0) (nk : s q.k ≠ q.c)
    (ai : x (D.mark q.i) = 0) (ni : s q.i ≠ q.b) :
    g.payout x s ≤ clipSum (w.src j q.k q.c) (w.src j q.i q.b) x s := by
  have lt := q.earlier.trans q.below
  have e : D.mark q.k = D.mark q.i + D.value g.M g.d :=
    (cancel_right g.eq.symm).symm.trans (add_comm _ _)
  have e' : D.mark q.i = D.mark q.k + D.value g.M g.d :=
    (cancel_left g.eq.symm).symm.trans (add_comm _ _)
  have a := token_paid hw g.p hp (ex _ g.p _ _ _ e tie.ge) q.below ak nk
  have b := token_paid hw g.r hr (ex _ g.r _ _ _ e' tie.le) lt ai ni
  rw [payout,g.read_keys s ak ai,amount,clipSum]
  split
  next h =>
    obtain ⟨za,zb,zt,zd⟩ := h
    have ev : D.PairEventAt x s q.k q.i g.M g.d :=
      ⟨ak,ai,e,zt,g.slot_zero x ak ai,of_decide_eq_true zd⟩
    have paid := pairs _ _ _ _ _ _ ev (a.2 za) (b.2 zb)
    refine le_min (by norm_num) ?_
    linarith only [paid,request_src reg hh hw q.below ak nk,request_src reg hh hw lt ai ni]
  rw [Nat.cast_min,Nat.cast_add,Nat.cast_ofNat]
  refine le_min ?_ ?_
  · exact (div_le_iff₀ (by norm_num)).mpr (by rw [one_mul];exact min_le_right _ _)
  rw [div_le_iff₀ (by norm_num)]
  refine (min_le_left _ _).trans ?_
  linarith only [a.1,b.1]

theorem source (hpc : ¬D.pairedChild j) (b C z : Bool) :
    g.quota / 16384 ≤ D.stageMean j b C (if z then !C else false)
      (panelExcess (Profile.single q) (if z then 55 else 33) (w.src j q.k q.c) (w.src j q.i q.b)) := by
  refine (g.on_stage reg hh hpc b C z).trans (D.stage_mono _ _ _ _ ?_)
  intro x s
  let K : ℕ := if z then 55 else 33
  by_cases he : ((Profile.single q).item x s).key = K
  · obtain ⟨ak,nk,ai,ni⟩ := active_two q (show K = 55 ∨ K = 33 by cases z <;> simp [K]) he
    exact mul_le_mul_of_nonneg_left (g.realize reg hh hw ex pairs tie hp hr ak nk ai ni)
      (ind_nonneg _)
  unfold K at he
  simp [panelExcess,Profile.event,ind,he]

end Frame
end Reservations.Selection.System.Transfer.Joint
#print axioms Reservations.Selection.System.Transfer.Joint.Frame.source
