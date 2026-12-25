import Reservations.Nine

/-!
# The Bernoulli tails in the seven-position potential

Only thresholds one and two occur. The two finite formulas below
are the no-success and one-success probabilities. They include trials
with probability zero or one and never divide by a failure probability.
-/
noncomputable section
namespace Reservations.Exterior.Exchange.Trial
open Finset
open scoped Classical
variable {I : Type} [DecidableEq I] {D : Finset I} {r : I → ℝ}

def none (D : Finset I) (r : I → ℝ) := ∏ i ∈ D, (1-r i)
def once (D : Finset I) (r : I → ℝ) := ∑ i ∈ D, r i * none (D.erase i) r

def tail (D : Finset I) (r : I → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else if k = 1 then 1 - none D r else 1 - none D r - once D r

theorem none_insert {i : I} (hi : i ∉ D) :
    none (insert i D) r = (1-r i)*none D r := by rw [none,prod_insert hi]; rfl

theorem once_insert {i : I} (hi : i ∉ D) :
    once (insert i D) r = r i * none D r + (1-r i)*once D r := by
  rw [once,sum_insert hi,erase_insert hi,once,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro j hj
  have ne : j ≠ i := fun h => hi (h ▸ hj)
  rw [erase_insert_of_ne ne.symm,none_insert (fun h => hi (mem_of_mem_erase h))]
  ring

theorem recurrence {i : I} (hi : i ∉ D) {k : ℕ} (hk : k ≤ 2) :
    tail (insert i D) r k = (1-r i) * tail D r k + r i * tail D r (k-1) := by
  interval_cases k <;> norm_num [tail,none_insert hi,once_insert hi] <;> ring

theorem erase {i : I} (hi : i ∈ D) {k : ℕ} (hk : k ≤ 2) :
    tail D r k = (1-r i) * tail (D.erase i) r k + r i * tail (D.erase i) r (k-1) := by
  have h := recurrence (r := r) (notMem_erase i D) hk
  rwa [insert_erase hi] at h

omit [DecidableEq I] in
theorem none_nonneg (hr : ∀ i, r i ≤ 1) : 0 ≤ none D r :=
  prod_nonneg fun i _ => sub_nonneg.mpr (hr i)

theorem once_nonneg (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) : 0 ≤ once D r :=
  sum_nonneg fun i _ => mul_nonneg (hr i).1 (none_nonneg (fun j => (hr j).2))

theorem zero (hz : ∀ i ∈ D, r i = 0) (k : ℕ) :
    tail D r k = if k = 0 then 1 else 0 := by
  have hn : none D r = 1 := prod_eq_one fun i hi => by rw [hz i hi,sub_zero]
  have ho : once D r = 0 := sum_eq_zero fun i hi => by rw [hz i hi,zero_mul]
  simp [tail,hn,ho]

theorem nonneg (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) {k : ℕ} (hk : k ≤ 2) :
    0 ≤ tail D r k := by
  induction D using Finset.induction_on generalizing k with
  | empty => rw [zero (by simp)]; split <;> norm_num
  | @insert i D hi ih =>
    rw [recurrence hi hk]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hr i).2) (ih hk))
      (mul_nonneg (hr i).1 (ih (by omega)))

theorem mono (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) {k : ℕ} (hk : k ≤ 2) :
    tail D r k ≤ tail D r (k-1) := by
  have hn : 0 ≤ none D r := none_nonneg fun i => (hr i).2
  have ho : 0 ≤ once D r := once_nonneg hr
  interval_cases k <;> norm_num [tail] <;> linarith

theorem average {Ω : Type} [Fintype Ω] (q : Law Ω)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) {i : I} (hi : i ∈ D)
    {k : ℕ} (hk : k ≤ 2) (extra : Ω → ℕ) (one : ∀ w, extra w ≤ 1)
    (he : q.avg (fun w => (extra w : ℝ)) ≤ r i) :
    q.avg (fun w => tail (D.erase i) r (k - extra w)) ≤ tail D r k := by
  rw [erase hi hk]
  have h := q.counter_mean _ _ (r i) (mono (D := D.erase i) hr hk) _ he
  refine le_trans (q.avg_mono fun w => ?_) h
  have hw : extra w = 0 ∨ extra w = 1 := by have := one w; omega
  rcases hw with hw|hw <;> simp [hw]

end Reservations.Exterior.Exchange.Trial
