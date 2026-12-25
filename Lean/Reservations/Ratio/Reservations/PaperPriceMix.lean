import Reservations.PaperEarlyNet

/-!
# Mixed early and postponed charges in §13

The ordinary and extra-equation components of an early test together
cost at most 5/128. A postponed test costs at most twice 5/256.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

def testMix (T : PaperTests J A) {j : J} (q : D.SinglePair j)
    (V : Mask A → (J → Bool) → Prop) (c : A) :=
  D.E 0 (fun x => D.lateFactor q c x * (miss (D.mark q.k) x *
    ∑ s, ind (D.rawFail T q.k c x s ∧ ¬V x s)))

theorem early_mix (T : PaperTests J A) {j : J} (q : D.SinglePair j)
    (V : Mask A → (J → Bool) → Prop) {c : A} (hc : D.Below (D.ht q.i) c)
    (h : 128 * D.E 0 (fun x => miss (D.mark q.k) x *
      ∑ s, ind (D.rawFail T q.k c x s ∧ ¬V x s)) ≤ 3 * samples J)
    (h' : 64 * D.E 0 (fun x => (1 - miss (D.mark q.i) x) * (miss (D.mark q.k) x *
      ∑ s, ind (D.rawFail T q.k c x s ∧ ¬V x s))) ≤ samples J) :
    D.testMix T q V c ≤ 5 * samples J / 128 := by
  have hf (x : Mask A) : D.lateFactor q c x = 1 + (1 - miss (D.mark q.i) x) := by
    rw [lateFactor,ite_eq_left hc]
    ring
  simp only [testMix,hf,add_mul,one_mul,D.E_add]
  linarith only [h,h']

theorem late_mix (T : PaperTests J A) {j : J} (q : D.SinglePair j)
    (V : Mask A → (J → Bool) → Prop) {c : A} (hc : ¬D.Below (D.ht q.i) c)
    (h : 256 * D.E 0 (fun x => miss (D.mark q.k) x *
      ∑ s, ind (D.rawFail T q.k c x s ∧ ¬V x s)) ≤ 5 * samples J) :
    D.testMix T q V c ≤ 5 * samples J / 128 := by
  simp only [testMix,lateFactor,ite_eq_right hc,D.E_mul]
  linarith only [h]

theorem early_net (T : PaperTests J A) {j : J} (q : D.SinglePair j)
    (V : Mask A → (J → Bool) → Prop)
    (hm : D.Below (D.ht q.i) (D.mark q.k))
    (hf : ∀ x s, V x (flip q.i s) ↔ V x s)
    (excl : ∀ x s, ind (D.ExclAt (D.paperRule T) x s q.k q.c) ≤
      ind (V x s) + D.testRem T V q.k q.c x s)
    (mix : ∀ c ∈ T.opp q.k q.c, D.testMix T q V c ≤ 5 * samples J / 128)
    {r : ℝ} (cost : D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, ind (V x s)) +
      D.E 0 (fun x => (1-miss (D.mark q.i) x) * (miss (D.mark q.k) x *
        ∑ s, ind (V x s))) + 5 * samples J / 64 ≤ (3/4 - 4*r)*samples J) :
    D.NetPrice T q (D.withEarly T q V) r := by
  refine ⟨D.withEarly_flip T q V hf hm,D.withEarly_excl T q V excl,?_⟩
  let B := D.withEarly T q V
  have total : ∑ c ∈ T.opp q.k q.c, D.testMix T q V c ≤ 5 * samples J / 64 := by
    have h := sum_le_sum mix
    rw [sum_const,nsmul_eq_mul] at h
    have hcard : ((T.opp q.k q.c).card : ℝ) ≤ 2 := by exact_mod_cast T.opp_two _ _
    have hp := samples_pos (J:=J)
    linarith only [h,mul_le_mul_of_nonneg_right hcard hp.le]
  have eval : D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, ind (B x s) +
      (1-miss (D.mark q.i) x) * (miss (D.mark q.k) x * ∑ s, ind (B x s)) +
      2*(miss (D.mark q.k) x * ∑ s, D.testRem T B q.k q.c x s)) ≤
    D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, ind (V x s) +
      (1-miss (D.mark q.i) x) * (miss (D.mark q.k) x * ∑ s, ind (V x s)) +
      ∑ c ∈ T.opp q.k q.c, D.lateFactor q c x * (miss (D.mark q.k) x *
        ∑ s, ind (D.rawFail T q.k c x s ∧ ¬V x s))) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    have h := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => D.withEarly_point T q V x s
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_comm] at h
    simp only [←mul_sum] at h
    have eq : ∑ c ∈ T.opp q.k q.c, D.lateFactor q c x * (miss (D.mark q.k) x *
          ∑ s, ind (D.rawFail T q.k c x s ∧ ¬V x s)) =
        miss (D.mark q.k) x * ∑ c ∈ T.opp q.k q.c, D.lateFactor q c x *
          ∑ s, ind (D.rawFail T q.k c x s ∧ ¬V x s) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [eq]
    unfold B
    linarith only [mul_le_mul_of_nonneg_left h (miss_bounds (D.mark q.k) x).1]
  rw [D.E_add,D.E_add,D.E_mul,D.rem_cost,D.E_add,D.E_add,D.E_sum] at eval
  unfold B at eval
  unfold testMix at total
  linarith only [eval,total,cost]

end Reservations.Selection.System
