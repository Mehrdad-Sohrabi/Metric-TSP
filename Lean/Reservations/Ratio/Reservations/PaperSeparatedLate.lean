import Reservations.PaperLateTranslate

/-!
# High witnesses with postponed translates distinct from witness partners

The two ordinary witnesses yield 21/256 before the lower-slot term
and 22/256 when their marks are not complementary. The same pricing
works for an arbitrary mix of early and postponed tests.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 2000000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def AwayLate {j : J} (q : D.SinglePair j) (T : PaperTests J A) : Prop :=
  ∀ {m a : J} {u v : Bool}, D.ht a < D.ht m → D.mark q.k = D.value m u + D.value a v →
  ∀ t e, D.ht q.i ≤ D.ht t → D.value t e ∈ T.opp q.k q.c →
    D.mark q.k + D.mark t ≠ D.value m (!u) ∧ D.mark q.k + D.mark t ≠ D.value a (!v)

def MixedRate {j : J} (q : D.SinglePair j) (r : ℝ) : Prop :=
  r ≤ 21/256 ∨ (r ≤ 22/256 ∧ ¬ D.Complementary q)

variable [Fintype J]

theorem mixed_net (hh : D.Distinct) (g : D.Regular)
    (T : PaperTests J A) {j m a : J} (q : D.SinglePair j)
    {u v : Bool} (am : D.ht a < D.ht m) (mk : D.ht m < D.ht q.i)
    (rep : D.mark q.k = D.value m u + D.value a v)
    (excl : ∀ x s, ind (D.ExclAt (D.paperRule T) x s q.k q.c) ≤
      ind (D.designPair m a u v x s) + D.testRem T (D.designPair m a u v) q.k q.c x s)
    (slots : ∀ c ∈ T.opp q.k q.c, ∃ t e, D.ht t < D.ht q.k ∧ c = D.value t e)
    (ordinary : ∀ c ∈ T.opp q.k q.c, 128 * D.E 0 (fun x => miss (D.mark q.k) x * ∑ s,
      ind (D.rawFail T q.k c x s ∧ ¬D.designPair m a u v x s)) ≤ 3 * samples J)
    (cond : ∀ c ∈ T.opp q.k q.c, 64 * D.E 0 (fun x => (1 - miss (D.mark q.i) x) *
      (miss (D.mark q.k) x * ∑ s,
        ind (D.rawFail T q.k c x s ∧ ¬D.designPair m a u v x s))) ≤ samples J)
    (away : D.AwayLate q T) {r : ℝ} (rate : D.MixedRate q r) :
    D.NetPrice T q (D.withEarly T q (D.designPair m a u v)) r := by
  have top := D.repr_top u v am rep
  have hm : D.Below (D.ht q.i) (D.mark q.k) := fun l h => top.1 l (by omega)
  refine D.early_net T q _ hm ?_ excl ?_ ?_
  · intro x s
    simp only [designPair,flip,(D.ht_ne mk).symm,(D.ht_ne (am.trans mk)).symm,↓reduceIte]
  · intro c hc
    by_cases early : D.Below (D.ht q.i) c
    · exact D.early_mix T q _ early (ordinary c hc) (cond c hc)
    apply D.late_mix T q _ early
    obtain ⟨t,e,lt,rfl⟩ := slots c hc
    have kt : D.ht q.i ≤ D.ht t := by
      by_contra! b
      exact early (fun l h => (D.top t e).1 l (by omega))
    have mt := mk.trans_le kt
    obtain ⟨ne1,ne2⟩ := away am rep t e kt hc
    have low : D.Below (D.ht t) (D.mark q.k) := fun l h => hm l (kt.trans h)
    by_cases h1 : D.Top (D.ht m) (D.mark q.k + D.mark t)
    · exact D.late_own hh g T mt lt low h1 ne1 _ (fun _ _ h h' => Or.inl ⟨h,h'⟩)
    by_cases h2 : D.Top (D.ht a) (D.mark q.k + D.mark t)
    · exact D.late_own hh g T (am.trans mt) lt low h2 ne2 _ (fun _ _ h h' => Or.inr ⟨h,h'⟩)
    exact D.high_opp_two _ hh g.complete top mt lt e u v (D.ht_ne am)
      (D.ht_ne (am.trans mt)).symm (fun l h e => h2 (e.symm ▸ h))
      (D.ht_ne mt).symm (fun l h e => h1 (e.symm ▸ h))
  have im := D.ht_ne (mk.trans q.earlier)
  have ia := D.ht_ne (am.trans (mk.trans q.earlier))
  have first := D.witness_designR hh g.complete u v (D.ht_ne am) im ia
  have hp := samples_pos (J:=J)
  rcases rate with le|⟨le,nc⟩
  · have h := D.witness_design_homR hh g.complete u v (D.ht_ne am) im ia (D.mark_below q.i)
    unfold designPair
    linarith only [first,h,mul_le_mul_of_nonneg_right le hp.le]
  have h := D.design_improved hh g u v (D.ht_ne am) im ia (D.ht_ne q.earlier)
    (fun e => nc ⟨m,a,u,v,am,rep,Or.inl e⟩) (fun e => nc ⟨m,a,u,v,am,rep,Or.inr e⟩)
  unfold designPair at h ⊢
  linarith only [first,h,mul_le_mul_of_nonneg_right le hp.le]

end Reservations.Selection.System
