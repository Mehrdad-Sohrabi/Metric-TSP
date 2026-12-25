import Reservations.PaperAntiPrice

/-!
# Test-by-test pricing of the one-sided event in §13

Each test may place a larger event into the witness set, provided
its designation dependence points in the right direction. The
remaining part pays twice its unrestricted charge.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def enlarged (T : PaperTests J A) {j : J} (q : D.SinglePair j)
    (V : Mask A → (J → Bool) → Prop) (B : A → Mask A → (J → Bool) → Prop)
    (x : Mask A) (s : J → Bool) : Prop :=
  V x s ∨ ∃ c ∈ T.opp q.k q.c, B c x s

def fee (T : PaperTests J A) {j : J} (q : D.SinglePair j)
    (V : Mask A → (J → Bool) → Prop) (c : A) (B : Mask A → (J → Bool) → Prop)
    (x : Mask A) (s : J → Bool) : ℝ :=
  (2 - miss (D.mark q.i) x) * ind (B x s ∧ ¬V x s) +
    2 * ind (D.rawFail T q.k c x s ∧ ¬V x s ∧ ¬B x s)

theorem enlarged_excl (T : PaperTests J A) {j : J} (q : D.SinglePair j)
    (V : Mask A → (J → Bool) → Prop) (B : A → Mask A → (J → Bool) → Prop)
    (excl : ∀ x s, ind (D.ExclAt (D.paperRule T) x s q.k q.c) ≤
      ind (V x s) + D.testRem T V q.k q.c x s) (x s) :
    ind (D.ExclAt (D.paperRule T) x s q.k q.c) ≤
      ind (D.enlarged T q V B x s) + D.testRem T (D.enlarged T q V B) q.k q.c x s := by
  by_cases h : D.enlarged T q V B x s
  · rw [ind_oneP h]
    exact le_add_of_le_of_nonneg (ind_le_one _) (D.testRem_nonneg _ _ _ _ _ _)
  have h' : ¬ V x s := fun hit => h (Or.inl hit)
  simpa only [testRem,h,h',not_false_eq_true,and_true,ind_zeroP h,ind_zeroP h'] using excl x s

theorem enlarged_point (T : PaperTests J A) {j : J} (q : D.SinglePair j)
    (V : Mask A → (J → Bool) → Prop) (B : A → Mask A → (J → Bool) → Prop) (x s) :
    (2 - miss (D.mark q.i) x) * ind (D.enlarged T q V B x s) +
      2 * D.testRem T (D.enlarged T q V B) q.k q.c x s ≤
    (2 - miss (D.mark q.i) x) * ind (V x s) +
      ∑ c ∈ T.opp q.k q.c, D.fee T q V c (B c) x s := by
  have nz : 0 ≤ 2 - miss (D.mark q.i) x := by linarith only [(miss_bounds (D.mark q.i) x).2]
  have side (c) (_ : c ∈ T.opp q.k q.c) : 0 ≤ D.fee T q V c (B c) x s :=
    add_nonneg (mul_nonneg nz (ind_nonneg _)) (mul_nonneg (by norm_num) (ind_nonneg _))
  by_cases h : D.enlarged T q V B x s
  · have rem : D.testRem T (D.enlarged T q V B) q.k q.c x s = 0 := by
      simp [testRem,h,ind]
    rw [rem,mul_zero,add_zero,ind_oneP h,mul_one]
    by_cases hit : V x s
    · rw [ind_oneP hit,mul_one]
      exact le_add_of_nonneg_right (sum_nonneg side)
    rw [ind_zeroP hit,mul_zero,zero_add]
    obtain ⟨c,hc,f⟩ := h.resolve_left hit
    apply le_trans _ (single_le_sum side hc)
    rw [fee,ind_oneP (And.intro f hit),mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (ind_nonneg _))
  have hit : ¬V x s := fun h' => h (Or.inl h')
  rw [ind_zeroP h,ind_zeroP hit]
  apply add_le_add le_rfl
  unfold testRem
  rw [mul_sum]
  apply sum_le_sum
  intro c hc
  have no : ¬B c x s := fun f => h (Or.inr ⟨c,hc,f⟩)
  apply le_add_of_nonneg_of_le (mul_nonneg nz (ind_nonneg _))
  exact mul_le_mul_of_nonneg_left (ind_imp fun f => ⟨f.1,hit,no⟩) (by norm_num)

variable [Fintype J]

def Priced (T : PaperTests J A) {j : J} (q : D.SinglePair j)
    (V : Mask A → (J → Bool) → Prop) (c : A) : Prop :=
  ∃ B : Mask A → (J → Bool) → Prop, (∀ x s, s q.i = q.b → B x (flip q.i s) → B x s) ∧
    D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, D.fee T q V c B x s) ≤ 5 * samples J / 128

theorem anti_net (T : PaperTests J A) {j : J} (q : D.SinglePair j)
    (V : Mask A → (J → Bool) → Prop)
    (hf : ∀ x s, V x (flip q.i s) ↔ V x s)
    (excl : ∀ x s, ind (D.ExclAt (D.paperRule T) x s q.k q.c) ≤
      ind (V x s) + D.testRem T V q.k q.c x s)
    (mix : ∀ c ∈ T.opp q.k q.c, D.Priced T q V c)
    {r : ℝ} (cost : D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, ind (V x s)) +
      D.E 0 (fun x => (1-miss (D.mark q.i) x) * (miss (D.mark q.k) x *
        ∑ s, ind (V x s))) + 5 * samples J / 64 ≤ (3/4 - 4*r)*samples J) :
    ∃ W, D.AntiPrice T q W r := by
  unfold Priced at mix
  choose! B good using mix
  let W := D.enlarged T q V B
  refine ⟨W,?_,D.enlarged_excl T q V B excl,?_⟩
  · intro x s h active
    rcases active with h'|⟨c,hc,h'⟩
    · exact Or.inl ((hf x s).mp h')
    exact Or.inr ⟨c,hc,(good c hc).1 x s h h'⟩
  have total : ∑ c ∈ T.opp q.k q.c,
      D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, D.fee T q V c (B c) x s) ≤
      5 * samples J / 64 := by
    have h := sum_le_sum fun c hc => (good c hc).2
    rw [sum_const,nsmul_eq_mul] at h
    have hcard : ((T.opp q.k q.c).card : ℝ) ≤ 2 := by exact_mod_cast T.opp_two _ _
    have hp := samples_pos (J:=J)
    linarith only [h,mul_le_mul_of_nonneg_right hcard hp.le]
  have eval : D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, ind (W x s) +
      (1-miss (D.mark q.i) x) * (miss (D.mark q.k) x * ∑ s, ind (W x s)) +
      2*(miss (D.mark q.k) x * ∑ s, D.testRem T W q.k q.c x s)) ≤
    D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, ind (V x s) +
      (1-miss (D.mark q.i) x) * (miss (D.mark q.k) x * ∑ s, ind (V x s)) +
      ∑ c ∈ T.opp q.k q.c, miss (D.mark q.k) x * ∑ s, D.fee T q V c (B c) x s) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    have h := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) =>
      D.enlarged_point T q V B x s
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_comm] at h
    rw [←mul_sum]
    unfold W
    linarith only [mul_le_mul_of_nonneg_left h (miss_bounds (D.mark q.k) x).1]
  rw [D.E_add,D.E_add,D.E_mul,D.rem_cost,D.E_add,D.E_add,D.E_sum] at eval
  linarith only [eval,total,cost]

end Reservations.Selection.System
