import Reservations.PaperSharpLate

/-!
# Absorbing early opposite tests in the high-case witness event

An early test is known before the designation at the lower owner.
Only postponed tests pay twice their unrestricted cost. Each early
test instead pays its ordinary cost and its conditioned cost.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 2000000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def rawFail (T : PaperTests J A) (i : J) (c : A) (x : Mask A) (s : J → Bool) :=
  D.mark i + c ∈ D.LR (D.paperRule T) x s (D.ht i) ∧
    D.mark i ∉ D.LR (D.paperRule T) x s (D.ht i)

def withEarly (T : PaperTests J A) {j : J} (q : D.SinglePair j)
    (V : Mask A → (J → Bool) → Prop) (x : Mask A) (s : J → Bool) : Prop :=
  V x s ∨ ∃ c ∈ T.opp q.k q.c, D.Below (D.ht q.i) c ∧ D.rawFail T q.k c x s

def lateFactor {j : J} (q : D.SinglePair j) (c : A) (x : Mask A) : ℝ :=
  if D.Below (D.ht q.i) c then 2 - miss (D.mark q.i) x else 2

theorem withEarly_flip (T : PaperTests J A) {j : J} (q : D.SinglePair j)
    (V : Mask A → (J → Bool) → Prop) (hf : ∀ x s, V x (flip q.i s) ↔ V x s)
    (hm : D.Below (D.ht q.i) (D.mark q.k)) (x s) :
    D.withEarly T q V x (flip q.i s) ↔ D.withEarly T q V x s := by
  unfold withEarly
  rw [hf]
  apply or_congr_right
  apply exists_congr
  intro c
  apply and_congr_right
  intro _
  apply and_congr_right
  intro low
  have st (z : A) (hz : D.Below (D.ht q.i) z) :
      z ∈ D.LR (D.paperRule T) x (flip q.i s) (D.ht q.k) ↔
      z ∈ D.LR (D.paperRule T) x s (D.ht q.k) := by
    rw [D.stableR _ _ _ hz q.earlier.le, D.stableR _ _ s hz q.earlier.le,
      D.LR_flip_le _ _ _ _ le_rfl]
  unfold rawFail
  rw [st _ hm, st _ (D.below_add hm low)]

theorem withEarly_excl (T : PaperTests J A) {j : J} (q : D.SinglePair j)
    (V : Mask A → (J → Bool) → Prop)
    (excl : ∀ x s, ind (D.ExclAt (D.paperRule T) x s q.k q.c) ≤
      ind (V x s) + D.testRem T V q.k q.c x s) (x s) :
    ind (D.ExclAt (D.paperRule T) x s q.k q.c) ≤
      ind (D.withEarly T q V x s) + D.testRem T (D.withEarly T q V) q.k q.c x s := by
  by_cases h : D.withEarly T q V x s
  · rw [ind_oneP h]
    exact le_add_of_le_of_nonneg (ind_le_one _) (D.testRem_nonneg _ _ _ _ _ _)
  have h' : ¬ V x s := fun hit => h (Or.inl hit)
  simpa only [testRem,h,h',not_false_eq_true,and_true,ind_zeroP h,ind_zeroP h'] using excl x s

theorem withEarly_point (T : PaperTests J A) {j : J} (q : D.SinglePair j)
    (V : Mask A → (J → Bool) → Prop) (x s) :
    (2-miss (D.mark q.i) x) * ind (D.withEarly T q V x s) +
        2*D.testRem T (D.withEarly T q V) q.k q.c x s ≤
    (2-miss (D.mark q.i) x) * ind (V x s) + ∑ c ∈ T.opp q.k q.c,
      D.lateFactor q c x * ind (D.rawFail T q.k c x s ∧ ¬V x s) := by
  have nz : 0 ≤ 2 - miss (D.mark q.i) x := by linarith only [(miss_bounds (D.mark q.i) x).2]
  have side (c) (_ : c ∈ T.opp q.k q.c) :
      0 ≤ D.lateFactor q c x * ind (D.rawFail T q.k c x s ∧ ¬V x s) := by
    apply mul_nonneg _ (ind_nonneg _)
    unfold lateFactor
    split <;> linarith
  by_cases h : D.withEarly T q V x s
  · have rem : D.testRem T (D.withEarly T q V) q.k q.c x s = 0 := by
      simp [testRem,h,ind]
    rw [rem,mul_zero,add_zero,ind_oneP h,mul_one]
    by_cases hit : V x s
    · rw [ind_oneP hit,mul_one]
      exact le_add_of_nonneg_right (sum_nonneg side)
    rw [ind_zeroP hit,mul_zero,zero_add]
    obtain ⟨c,hc,low,f⟩ := h.resolve_left hit
    have hle := single_le_sum side hc
    rw [ind_oneP (And.intro f hit),mul_one,lateFactor,ite_eq_left low] at hle
    exact hle
  have hit : ¬V x s := fun h' => h (Or.inl h')
  rw [ind_zeroP h,ind_zeroP hit]
  apply add_le_add le_rfl
  unfold testRem
  rw [mul_sum]
  apply sum_le_sum
  intro c hc
  by_cases low : D.Below (D.ht q.i) c
  · have no : ¬D.rawFail T q.k c x s := fun f => h (Or.inr ⟨c,hc,low,f⟩)
    have zero := ind_zeroP (fun f : D.rawFail T q.k c x s ∧ ¬D.withEarly T q V x s => no f.1)
    exact le_trans (by unfold rawFail at zero; rw [zero,mul_zero]) (side c hc)
  rw [lateFactor,ite_eq_right low]
  exact mul_le_mul_of_nonneg_left (ind_imp fun f => ⟨f.1,hit⟩) (by norm_num)

end Reservations.Selection.System
