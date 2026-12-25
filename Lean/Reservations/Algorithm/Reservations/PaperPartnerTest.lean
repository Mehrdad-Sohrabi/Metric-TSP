import Reservations.PaperPartnerCharge
import Reservations.PaperAntiNet

/-!
# The special designation at the lower mark in §13

An ordinary early test goes into the exclusion event and an ordinary
late test goes into the remaining charge. A partner test goes into the
exclusion via its two designation indicators. At the lower index this
last step needs the correct orientation of the opposite slot.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

theorem price_mix (T : PaperTests J A) {j : J} (q : D.SinglePair j)
    (V : Mask A → (J → Bool) → Prop) (hm : D.Below (D.ht q.i) (D.mark q.k)) {c : A}
    (mix : D.testMix T q V c ≤ 5*samples J/128) : D.Priced T q V c := by
  by_cases early : D.Below (D.ht q.i) c
  · refine ⟨D.rawFail T q.k c,?_,?_⟩
    · intro x s _
      have st (z : A) (hz : D.Below (D.ht q.i) z) :
          z ∈ D.LR (D.paperRule T) x (flip q.i s) (D.ht q.k) ↔
          z ∈ D.LR (D.paperRule T) x s (D.ht q.k) := by
        rw [D.stableR _ _ _ hz q.earlier.le, D.stableR _ _ s hz q.earlier.le,
          D.LR_flip_le _ _ _ _ le_rfl]
      unfold rawFail
      rw [st _ hm, st _ (D.below_add hm early)]
      exact id
    · have z (x s) : ind (D.rawFail T q.k c x s ∧ ¬V x s ∧ ¬D.rawFail T q.k c x s) = 0 :=
        ind_zeroP (fun h => h.2.2 h.1)
      simp only [fee,z,mul_zero,add_zero,←mul_sum,mul_left_comm (miss (D.mark q.k) _)
        (2-miss (D.mark q.i) _)]
      simpa only [testMix,lateFactor,ite_eq_left early] using mix
  refine ⟨fun _ _ => False,fun _ _ _ => id,?_⟩
  simp only [fee,false_and,ind_zeroP (id : ¬False),mul_zero,zero_add,
    not_false_eq_true,and_true,←mul_sum,mul_left_comm (miss (D.mark q.k) _) 2]
  simpa only [testMix,lateFactor,ite_eq_right early] using mix

theorem price_block (hh : D.Distinct) (g : D.Regular) (T : PaperTests J A)
    {j t m a : J} (q : D.SinglePair j) {e u v : Bool}
    (mk : D.ht m < D.ht q.i) (ak : D.ht a < D.ht q.i) (ma : m ≠ a)
    (kt : D.ht q.i ≤ D.ht t) (ti : D.ht t < D.ht q.k)
    (low : D.Below (D.ht t) (D.mark q.k)) (z : D.mark q.k + D.mark t = D.value m (!u))
    (correct : t = q.i → (!e) = q.b) :
    D.Priced T q (D.designPair m a u v) (D.value t e) := by
  have hit (x s) (h : D.rawFail T q.k (D.value t e) x s) : D.blockingPair t m e u x s := by
    let ok := D.paperRule T
    have top : D.Top (D.ht t) (D.mark q.k + D.value t e) := by
      rw [add_comm]
      exact D.top_add_belowP (D.top t e) low
    obtain ⟨ht,hz⟩ := (D.entryR ok x s t top).mp (D.LR_mono ok x s (D.bound q.k).le h.1)
    have te : s t = !e := by
      apply bool_neP
      intro f
      rw [f,add_assoc,double_zero,add_zero] at hz
      exact h.2 (D.LR_mono ok x s ti.le hz)
    rw [te,add_assoc,D.partner,z] at hz
    exact ⟨⟨ht.1,te⟩,D.falls_designP ok (D.LR_mono ok x s (D.bound t).le hz)⟩
  refine ⟨D.blockingPair t m e u,?_,?_⟩
  · intro x s orient h
    have ht : s t = !e := by
      by_cases eq : t = q.i
      · exact (congrArg s eq).trans (orient.trans (correct eq).symm)
      simpa only [flip,eq,↓reduceIte] using h.1.2
    exact ⟨⟨h.1.1,ht⟩,h.2.1,by simpa only [flip,(D.ht_ne mk).symm,↓reduceIte] using h.2.2⟩
  have zero (x s) : ind (D.rawFail T q.k (D.value t e) x s ∧ ¬D.designPair m a u v x s ∧
      ¬D.blockingPair t m e u x s) = 0 := ind_zeroP (fun h => h.2.2 (hit x s h.1))
  simp only [fee,zero,mul_zero,add_zero]
  exact D.block_charge hh g (mk.trans_le kt) (ak.trans_le kt) ma ti e u v z

end Reservations.Selection.System
