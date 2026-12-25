import Reservations.CategoryFour
import Reservations.Charges

/-!
# A support argument for the common unmarked top

The conditional bound at an unmarked common top needs only support
on at most four singleton tests. Even fractional shares suffice.
Given the lower zero mark, the complement of the upper zero mark has
probability one half. Each singleton occurs on this complement with
conditional probability at most 1/8 by homogeneity. Thus the support
covers at most half of the complement. Since interpolation pays at most
1/2 outside the support, the complementary conditional mean is at most
3/4. The unconditional mean is 1/2, so the desired conditional mean is
at least 1/4.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

/-- On the donor's zero mark a positive need must be witnessed by one
of at most four positive C singletons. No assumption on the size of
the payment on a successful test is made. -/
def SingletonSupport {Z : D.Family} (w : OwnerPlan Z) : Prop :=
  ∀ (k : J) (m : ℕ), number (Z k).code = 0 → D.Top m (D.mark k) → (∀ M : J, D.ht M ≠ m) →
    ∃ S : Finset (J × Bool), S.card ≤ 4 ∧ (∀ r ∈ S, D.ht r.1 < D.ht k) ∧
      ∀ x s, x (D.mark k) = 0 → 0 < w.zeroNeed k x s → ∃ r ∈ S, D.PositiveC x s r.1 r.2

def outsideCharge (D : System I J A) (k i : J) (r : J × Bool) : Draw J A :=
  fun x s => (miss (D.mark k) x - miss (D.mark i) x * miss (D.mark k) x) *
    D.singleCharge r.1 r.2 x s

theorem outside_singleton (reg : D.Regular) (hh : D.Distinct)
    (k i : J) (r : J × Bool) (hr : D.ht r.1 < D.ht k) :
    D.mean (D.outsideCharge k i r) ≤ 1/32 := by
  let F₀ (x : Mask A) := miss (D.mark k) x * miss (D.value r.1 r.2) x * miss (D.mark r.1) x
  let F₁ (x : Mask A) := F₀ x * miss (D.mark i) x
  have h := D.single_mean hh reg hr r.2
  unfold chargeMean at h
  have he : (fun x s => miss (D.mark k) x * D.singleCharge r.1 r.2 x s) =
      (fun x s => F₀ x * ind (s r.1 = r.2)) := by
    funext x s
    unfold singleCharge F₀
    ring
  rw [he, D.coin_half] at h
  have half : D.E 0 F₀ / 2 ≤ D.E 0 F₁ :=
    D.E_halving_three reg.complete (D.mark_below k) (D.value_below r.1 r.2)
      (D.mark_below r.1) (D.mark_below i)
  have hf : D.outsideCharge k i r =
      (fun x s => F₀ x * ind (s r.1 = r.2) - F₁ x * ind (s r.1 = r.2)) := by
    funext x s
    unfold outsideCharge singleCharge F₁ F₀
    ring
  rw [hf,D.mean_sub,D.coin_half,D.coin_half]
  linarith only [half,h]

theorem outside_mass (reg : D.Regular) (hh : D.Distinct) {k i : J} (ne : i ≠ k)
    (S : Finset (J × Bool)) (hs : S.card ≤ 4) (hlt : ∀ r ∈ S, D.ht r.1 < D.ht k) :
    D.mean (fun x s => (miss (D.mark k) x - miss (D.mark i) x * miss (D.mark k) x) +
      ∑ r ∈ S, D.outsideCharge k i r x s) ≤ 3/8 := by
  have ma : D.mean (fun x (_ : J → Bool) => miss (D.mark k) x) = 1/2 := by
    rw [D.mean_ignore,D.miss_mean,D.fair_mark hh reg.complete]
    norm_num
  have mb : D.mean (fun x (_ : J → Bool) => miss (D.mark i) x * miss (D.mark k) x) = 1/4 := by
    rw [D.mean_ignore,D.fair_two hh reg.complete ne]
  have mc : (∑ r ∈ S, D.mean (D.outsideCharge k i r)) ≤ 1/8 := by
    calc
      _ ≤ ∑ _r ∈ S, (1:ℝ)/32 := sum_le_sum fun r hr => outside_singleton reg hh k i r (hlt r hr)
      _ ≤ 1/8 := by
        rw [sum_const,nsmul_eq_mul]
        have hcard : (S.card:ℝ) ≤ 4 := by exact_mod_cast hs
        linarith
  rw [D.mean_add,D.mean_sub,ma,mb,D.mean_sum S (D.outsideCharge k i)]
  linarith only [mc]

theorem source_outside (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hun : UnmarkedNeed w) (hsup : SingletonSupport w)
    {j : J} (q : D.SinglePair j) {m : ℕ} (ta : D.Top m (D.mark q.i))
    (hm : ∀ M : J, D.ht M ≠ m) :
    let F₀ : Draw J A := fun x s => miss (D.mark q.i) x *
      D.extendFee q.i q.b true (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s
    D.Readable (m+1) F₀ ∧ 1/16 ≤ D.mean (fun x s => miss (D.mark q.k) x * F₀ x s) ∧
      (∀ x s, F₀ x s ≤ 1) := by
  let F₀ : Draw J A := fun x s => miss (D.mark q.i) x *
    D.extendFee q.i q.b true (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s
  have h0 := zero_unmarked (Z := Z) ta hm
  obtain ⟨S,hs,hlt,hit⟩ := hsup _ m h0 ta hm
  have ne : q.k ≠ q.i := fun e => q.earlier.ne (congrArg D.ht e.symm)
  obtain ⟨rf,fee,one,cap⟩ := lower_fee_facts reg hh Z w hun q ta hm h0 true
  have ma : D.mean (fun x (_ : J → Bool) => ind (x (D.mark q.i) = 0)) = 1/2 := by
    change D.mean (fun x (_ : J → Bool) => miss (D.mark q.i) x) = 1/2
    rw [D.mean_ignore,D.miss_mean,D.fair_mark hh reg.complete]
    norm_num
  rw [ma] at one
  have me : D.mean F₀ = 1/4 := by
    let H : Draw J A := fun x s => lowerHigh q true (observe ![D.value q.i q.b] x) (s ∘ ![q.i])
    have hH : D.mean H = 1/4 := by unfold H; linarith only [one]
    change 8 * D.mean F₀ * D.mean H = 1/2 at fee
    rw [hH] at fee
    linarith only [fee]
  have bd (x : Mask A) (s : J → Bool) : F₀ x s ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (cap x s) (miss_bounds _ _).1).trans (by
      rw [mul_one]; exact (miss_bounds _ _).2)
  refine ⟨rf, ?_, bd⟩
  let G : Draw J A := fun x s =>
    miss (D.mark q.i) x - miss (D.mark q.k) x * miss (D.mark q.i) x +
      ∑ r ∈ S, D.outsideCharge q.i q.k r x s
  have cost : D.mean G ≤ 3/8 := outside_mass reg hh ne S hs hlt
  have point (x : Mask A) (s : J → Bool) :
      F₀ x s ≤ miss (D.mark q.k) x * F₀ x s + (1/2) * G x s := by
    by_cases hk : x (D.mark q.k) = 0
    · by_cases hi : x (D.mark q.i) = 0 <;> simp [G,outsideCharge,miss,ind,hk,hi]
    by_cases hi : x (D.mark q.i) = 0
    · have eg : G x s = 1 + ∑ r ∈ S, D.singleCharge r.1 r.2 x s := by
        simp [G,outsideCharge,miss,ind,hi,hk]
      have mg : miss (D.mark q.k) x = 0 := by simp [miss,ind,hk]
      rw [eg,mg]
      have nn : ∀ r ∈ S, 0 ≤ D.singleCharge r.1 r.2 x s :=
        fun r _ => (D.single_range r.1 r.2 x s).1
      by_cases hp : 0 < w.zeroNeed q.i x s
      · obtain ⟨r,hr,h₁,h₂,h₃⟩ := hit x s hi hp
        have hitr : D.singleCharge r.1 r.2 x s = 1 := by
          simp [singleCharge,miss,ind,h₁,h₂,h₃]
        have low := single_le_sum nn hr
        linarith only [low,hitr,bd x s]
      · have zero : w.zeroNeed q.i x s = 0 :=
          le_antisymm (le_of_not_gt hp) (w.zeroRange q.i x s).1
        have μ := D.stageMean_nonneg q.i q.b true false (fun x s => (w.zeroRange q.i x s).1)
        obtain ⟨no,hp'⟩ := code_zero_empty h0
        have mb := w.zeroBudget q.i no hp' q.b true
        have lim : (1/2 - D.stageMean q.i q.b true false (w.zeroNeed q.i)) /
            (1 - D.stageMean q.i q.b true false (w.zeroNeed q.i)) ≤ 1/2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        have mf : F₀ x s ≤ 1/2 := by
          unfold F₀ extendFee
          rw [stage_one reg hh (Z q.i) q.b true]
          simpa [miss,ind,hi,zero] using lim
        linarith only [mf,sum_nonneg nn]
    · simp [G,F₀,outsideCharge,miss,ind,hi,hk]
  have bound := D.mean_mono point
  rw [D.mean_add,D.mean_mul] at bound
  change 1/16 ≤ D.mean (fun x s => miss (D.mark q.k) x * F₀ x s)
  linarith only [bound,me,cost]

end Reservations.Selection.System
