import Reservations.Thinning
import Mathlib.Analysis.MeanInequalities

/-!
# Paying for a missed singleton

This part of Section 5 is deterministic once the sampled counts are
fixed. The first charge handles the case of distinct children. The
second uses ordered pairs in children of multiplicity at least two.
Only the triple and the no-singleton part at four require conditional
estimates, isolated here as two explicit residual indicators.
-/
noncomputable section
namespace Reservations.Exterior.Single
open Finset
open scoped Classical
set_option maxHeartbeats 750000
variable {I : Type}

def singles (S : Finset I) (N : I → ℕ) := S.filter (fun i => N i = 1)
def ordered (n : ℕ) := n*(n-1)
def lengthCharge (r : ℝ) (n : ℕ) := r^n / n
def pairCharge (r : ℝ) (n : ℕ) :=
  if n = 2 then (1-r^2)/2 else (1:ℝ)/(n+3*(n%2:ℕ))

theorem ordered_gain (n : ℕ) (h : n ≠ 1) :
    n + 3*(n%2) ≤ ordered n := by
  unfold ordered
  by_cases h2 : n ≤ 2
  · have hh : n = 0 ∨ n = 2 := by omega
    rcases hh with rfl|rfl <;> decide
  by_cases h3 : n = 3
  · subst n
    decide
  have hv := Nat.mul_le_mul_left n (show 3 ≤ n-1 by omega)
  omega

theorem joint_counts (S : Finset I) (N : I → ℕ) :
    ∃ l : ℕ, (∑ i ∈ S, N i) = (singles S N).card + l ∧ (l = 0 ∨ 2 ≤ l) ∧
      l + 3*(l%2) ≤ ∑ i ∈ S, ordered (N i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [singles]⟩
  | @insert i S hi ih =>
    obtain ⟨l,he,ho,hp⟩ := ih
    rw [sum_insert hi,sum_insert hi]
    by_cases h : N i = 1
    · have hh : singles (insert i S) N = insert i (singles S N) := by
        simp [singles,filter_insert,h]
      rw [hh,card_insert_of_notMem (by simp [singles,hi]),h]
      refine ⟨l,by omega,ho,?_⟩
      simpa [ordered] using hp
    · have hh : singles (insert i S) N = singles S N := by simp [singles,filter_insert,h]
      rw [hh]
      have hk := ordered_gain (N i) h
      exact ⟨N i+l,by omega,by omega,by omega⟩

theorem distinct_payment (S : Finset I) (N : I → ℕ) (r : I → ℝ)
    (hr : ∀ i ∈ S, 0 ≤ r i) {n : ℕ} (hn : 0 < n) (hs : (singles S N).card = n) :
    1-hit S N r ≤ ∑ i ∈ S, (N i:ℝ)*lengthCharge (r i) n := by
  let A := singles S N
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h0 : ∀ i ∈ A, 0 ≤ r i := fun i hi => hr i (mem_filter.mp hi).1
  have havg := Real.geom_mean_le_arith_mean_weighted A (fun _ => (n:ℝ)⁻¹)
    (fun i => r i ^ n) (fun _ _ => by positivity)
    (by rw [sum_const,nsmul_eq_mul,show A.card = n from hs,mul_inv_cancel₀ hn'.ne'])
    (fun i hi => pow_nonneg (h0 i hi) _)
  have hprod : (∏ i ∈ A, (r i ^ n) ^ (n:ℝ)⁻¹) = ∏ i ∈ A, r i := by
    apply prod_congr rfl
    intro i hi
    rw [← Real.rpow_natCast,← Real.rpow_mul (h0 i hi),mul_inv_cancel₀ hn'.ne',Real.rpow_one]
  rw [hprod] at havg
  rw [hit,sub_sub_cancel]
  refine havg.trans ?_
  have hsub : A ⊆ S := filter_subset .. 
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun i hi _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (pow_nonneg (hr i hi) _) hn'.le)))
  exact le_of_eq (sum_congr rfl fun i hi => by
    rw [(mem_filter.mp hi).2,Nat.cast_one,one_mul,lengthCharge,div_eq_mul_inv,mul_comm])

theorem removal_power {a : ℕ} (ha : 1 ≤ a) :
    (0.275:ℝ)^a * ((a:ℝ)+5) ≤ 2 := by
  induction a,ha using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    rw [pow_succ,Nat.cast_succ]
    have h1 : (0.275:ℝ) * ((n:ℝ)+1+5) ≤ n+5 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ih

theorem pair_fraction {a l : ℕ} (hl : 2 ≤ l) :
    (0.275:ℝ)^a * ((↑(a+l : ℕ):ℝ)+3*((a+l)%2:ℕ)) ≤ (↑(l+3*(l%2) : ℕ):ℝ) := by
  rcases Nat.eq_zero_or_pos a with he|he
  · subst a
    simp
  have hp : (0:ℝ) ≤ (0.275:ℝ)^a := by positivity
  have hm : ((((a+l)%2:ℕ):ℝ)) ≤ 1 := by exact_mod_cast (by omega : (a+l)%2 ≤ 1)
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have ha : 0 ≤ (a:ℝ)+3 := by positivity
  have hx := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl' ha) hp
  have hy := mul_le_mul_of_nonneg_right (removal_power he) (Nat.cast_nonneg (α:=ℝ) l)
  rw [Nat.cast_add,Nat.cast_add]
  push_cast
  linarith only [hx,hy,mul_le_mul_of_nonneg_left hm hp,Nat.cast_nonneg (α:=ℝ) (l%2)]

theorem power_bound (S : Finset I) (N : I → ℕ) (r : I → ℝ) {R : ℝ}
    (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ R) :
    1 - hit S N r ≤ R^(singles S N).card := by
  rw [hit,sub_sub_cancel,← prod_const]
  exact prod_le_prod₀ (fun i hi => (hr i (mem_filter.mp hi).1).1)
    (fun i hi => (hr i (mem_filter.mp hi).1).2)

theorem at_two (S : Finset I) (N : I → ℕ) (r : I → ℝ)
    (hn : (∑ i ∈ S, N i) = 2) (hs : (singles S N).card = 0) :
    1 - hit S N r ≤ ∑ i ∈ S, ((N i:ℝ) * lengthCharge (r i) 2 +
      (ordered (N i):ℝ)*pairCharge (r i) 2) := by
  have h0 : singles S N = ∅ := card_eq_zero.mp hs
  have he (i) (hi : i ∈ S) : N i = 0 ∨ N i = 2 := by
    have hle : N i ≤ ∑ j ∈ S, N j := single_le_sum (fun _ _ => Nat.zero_le _) hi
    have hh : N i ≠ 1 := fun h => notMem_empty i (h0 ▸
      (show i ∈ singles S N from mem_filter.mpr ⟨hi,h⟩))
    omega
  have hh : 1 - hit S N r = ∑ i ∈ S, (N i:ℝ)/2 := by
    unfold singles at h0
    rw [hit,h0,prod_empty,← sum_div,← Nat.cast_sum,hn]
    norm_num
  rw [hh]
  refine le_of_eq (sum_congr rfl fun i hi => ?_)
  rcases he i hi with h|h <;> norm_num [h,ordered,lengthCharge,pairCharge]
  ring

/-- The miss estimate on all layers except three and four, which
    receive their own conditional corrections. -/
theorem regular_miss (S : Finset I) (N : I → ℕ) (r : I → ℝ)
    (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ 0.275) {n : ℕ} (hn : (∑ i ∈ S, N i) = n)
    (hpos : 0 < n) (h3 : n ≠ 3) (h4 : n ≠ 4) :
    1 - hit S N r ≤ ∑ i ∈ S, ((N i:ℝ)*lengthCharge (r i) n +
      (ordered (N i):ℝ)*pairCharge (r i) n) := by
  obtain ⟨l,he,ho,hpairs⟩ := joint_counts S N
  rw [hn] at he
  have hf (i) (hi : i ∈ S) : 0 ≤ lengthCharge (r i) n :=
    div_nonneg (pow_nonneg (hr i hi).1 _) (Nat.cast_nonneg _)
  have hd (i) (hi : i ∈ S) : 0 ≤ pairCharge (r i) n := by
    unfold pairCharge
    split
    · obtain ⟨h1,h2⟩ := hr i hi
      apply div_nonneg _ (by norm_num)
      nlinarith
    · positivity
  rcases ho with rfl|hl
  · rw [sum_add_distrib]
    refine (distinct_payment S N r (fun i hi => (hr i hi).1) hpos (by omega)).trans ?_
    exact le_add_of_nonneg_right (sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg _) (hd i hi))
  by_cases h2 : n = 2
  · rw [h2]
    exact at_two S N r (hn.trans h2) (by omega)
  have _h5 : 5 ≤ n := by omega
  rw [sum_add_distrib]
  refine le_trans ?_ (le_add_of_nonneg_left
    (sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg _) (hf i hi)))
  simp only [pairCharge,ite_eq_right h2,← sum_mul,← Nat.cast_sum]
  rw [← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
  have hpow := mul_le_mul_of_nonneg_right (power_bound S N r hr)
    (show 0 ≤ (n:ℝ)+3*(n%2:ℕ) by positivity)
  rw [he] at hpow
  rw [he]
  exact (hpow.trans (pair_fraction hl)).trans (Nat.cast_le.mpr hpairs)


def triples (N : I → ℕ) (i : I) : ℝ := if N i = 3 then 1 else 0

theorem three_miss (S : Finset I) (N : I → ℕ) (r : I → ℝ)
    {R : ℝ} (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ R) (h0 : 0 ≤ R) (hu : R ≤ 0.275)
    (hn : (∑ i ∈ S, N i) = 3) :
    1-hit S N r ≤ (∑ i ∈ S, (N i:ℝ)*lengthCharge (r i) 3) +
      R/2 * ((∑ i ∈ S, ordered (N i) : ℕ):ℝ) + (1-3*R)*(∑ i ∈ S, triples N i) := by
  have hℓ : 0 ≤ ∑ i ∈ S, (N i:ℝ)*lengthCharge (r i) 3 :=
    sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (pow_nonneg (hr i hi).1 _) (Nat.cast_nonneg _))
  have hT (i) (_ : i ∈ S) : 0 ≤ triples N i := ite_nonneg zero_le_one le_rfl
  have ht := mul_nonneg (show 0 ≤ 1-3*R by linarith) (sum_nonneg hT)
  obtain ⟨l,he,ho,hpairs⟩ := joint_counts S N
  have hh := power_bound S N r hr
  rw [hn] at he
  rcases ho with rfl|hl
  · have h := distinct_payment S N r (fun i hi => (hr i hi).1) (by decide : 0 < (3:ℕ)) (by omega)
    exact h.trans ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right ht))
  rcases (show (singles S N).card = 1 ∨ (singles S N).card = 0 by omega) with hs|hs
  · rw [hs,pow_one] at hh
    have ho : (2:ℝ) ≤ (↑(∑ i ∈ S, ordered (N i) : ℕ):ℝ) :=
      by exact_mod_cast (show 2 ≤ ∑ i ∈ S, ordered (N i) by omega)
    linarith only [hℓ,hh,ht,mul_le_mul_of_nonneg_left ho h0]
  · rw [hs,pow_zero] at hh
    have hl3 : l = 3 := by omega
    rw [hl3] at hpairs
    have ht3 : ∃ i ∈ S, N i = 3 := by
      by_contra! hm
      have hle : ∑ i ∈ S, ordered (N i) ≤ ∑ i ∈ S, N i := by
        apply sum_le_sum
        intro i hi
        have h3 := hm i hi
        have hle : N i ≤ ∑ j ∈ S, N j := single_le_sum (fun _ _ => Nat.zero_le _) hi
        exact mul_le_of_le_one_right (Nat.zero_le _) (by omega)
      omega
    obtain ⟨i,hi,h3⟩ := ht3
    have hl' : (6:ℝ) ≤ (↑(∑ i ∈ S, ordered (N i) : ℕ):ℝ) :=
      by exact_mod_cast (show 6 ≤ ∑ i ∈ S, ordered (N i) by omega)
    have htr := single_le_sum hT hi
    rw [triples,ite_eq_left h3] at htr
    linarith only [hℓ,hh,mul_le_mul_of_nonneg_left hl' h0,
      mul_le_mul_of_nonneg_left htr (show 0 ≤ 1-3*R by linarith)]

theorem four_miss (S : Finset I) (N : I → ℕ) (r : I → ℝ)
    {R c : ℝ} (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ R)
    (hc : 0 ≤ c) (h1 : R ≤ 6*c) (h2 : R^2 ≤ 2*c)
    (hn : (∑ i ∈ S, N i) = 4) :
    1-hit S N r ≤ (∑ i ∈ S, (N i:ℝ)*lengthCharge (r i) 4) +
      c * ((∑ i ∈ S, ordered (N i) : ℕ):ℝ) +
      (1-4*c) * (if (singles S N).card = 0 then (1:ℝ) else 0) := by
  have hℓ : 0 ≤ ∑ i ∈ S, (N i:ℝ)*lengthCharge (r i) 4 :=
    sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (pow_nonneg (hr i hi).1 _) (Nat.cast_nonneg _))
  obtain ⟨l,he,ho,hpairs⟩ := joint_counts S N
  have hh := power_bound S N r hr
  rw [hn] at he
  rcases ho with rfl|hl
  · have h := distinct_payment S N r (fun i hi => (hr i hi).1) (by decide : 0 < (4:ℕ)) (by omega)
    rw [ite_eq_right (by omega : (singles S N).card ≠ 0),mul_zero,add_zero]
    exact h.trans (le_add_of_nonneg_right (by positivity))
  have hm {m : ℕ} (h : m ≤ ∑ i ∈ S, ordered (N i)) :
      c*m ≤ c*((∑ i ∈ S, ordered (N i) : ℕ):ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hc
  rcases (show (singles S N).card = 0 ∨ (singles S N).card = 1 ∨ (singles S N).card = 2
    by omega) with hs|hs|hs
  · have hp := hm (m:=4) (by omega)
    norm_num [hs] at hh hp ⊢
    linarith
  · have hp := hm (m:=6) (by omega)
    norm_num [hs] at hh hp ⊢
    linarith
  · have hp := hm (m:=2) (by omega)
    norm_num [hs] at hh hp ⊢
    linarith

theorem endpoint_parameters (mixed : Bool) :
    let R : ℝ := if mixed then 0.275 else 0.20
    let c : ℝ := if mixed then 1/20 else 1/30
    0 ≤ R ∧ R ≤ 0.275 ∧ 0 ≤ c ∧ 4*c ≤ 1 ∧ R ≤ 6*c ∧ R^2 ≤ 2*c := by
  cases mixed <;> norm_num

end Reservations.Exterior.Single
