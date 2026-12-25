import Reservations.CloudWallMinor
import Reservations.CloudWallNarrowQuote

/-! The ignored incoming edges and the improved estimate for both poles
refer to the same fixed conditional tree distribution. -/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset Score
open scoped Classical
set_option maxHeartbeats 3300000
set_option maxRecDepth 5500

variable {ι κ : Type} (S : Finset ι) (off : ι → Prop) (m b : ι → ℝ)

def needsCharge (S : Finset ι) (off : ι → Prop) (b : ι → ℝ) :=
  ∃ i ∈ S, off i ∧ 0.335 < b i

theorem charge_threshold {z e : ℝ} (nn : ∀ i ∈ S, 0 ≤ b i)
    (mass : ∑ i ∈ S.filter off, b i ≤ e+z)
    (has : needsCharge S off b) : 0.335 < e+z := by
  obtain ⟨i,hi,on,big⟩ := has
  exact big.trans_le ((single_le_sum (f:=b) (fun j hj => nn j (mem_filter.mp hj).1)
    (mem_filter.mpr ⟨hi,on⟩)).trans mass)

private theorem sparse {z e D : ℝ} (he : e ≤ 0.312) (hu : z ≤ 0.295) (hd : 0 ≤ D)
    (hm : ∀ i ∈ S, 0 ≤ m i) (hb : ∀ i ∈ S, m i ≤ b i)
    (mass : ∑ i ∈ S.filter off, b i ≤ e+z)
    (eq : D = e/2-∑ i ∈ S.filter off, (b i-m i))
    (nn : 0 ≤ targetFee e z (needsCharge S off b)) :
    let a := needsCharge S off b
    (∀ i ∈ S, off i → limitAt z < b i → cutAt a ≤ b i ∧ m i ≤ e/2+z+D) ∧
    (∑ i ∈ S, if off i ∧ limitAt z < b i then targetFee e z a + 0.125*D else 0) ≤
      targetFee e z a + 0.125*D := by
  intro a
  let F := fun i => off i ∧ limitAt z < b i
  have unique {i j} (ix : i ∈ S) (iy : F i) (jx : j ∈ S) (jy : F j) : i = j := by
    by_contra ne
    have sub : ({i,j} : Finset ι) ⊆ S.filter off :=
      insert_subset (mem_filter.mpr ⟨ix,iy.1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨jx,jy.1⟩))
    have sum := (sum_le_sum_of_subset_of_nonneg sub (f:=b)
      (fun k hk _ => (hm k (mem_filter.mp hk).1).trans (hb k (mem_filter.mp hk).1))).trans mass
    rw [sum_pair ne] at sum
    have bd : e+z ≤ 2*limitAt z := by
      unfold limitAt
      split <;> linarith
    linarith only [iy.2,jy.2,sum,bd]
  constructor
  · intro i hi on big
    constructor
    · unfold cutAt
      split
      · rename_i has
        obtain ⟨j,hj,oj,bj⟩ := has
        have fj : F j := ⟨oj,by unfold limitAt;split <;> linarith only [bj]⟩
        rw [unique hi ⟨on,big⟩ hj fj]
        exact bj.le
      exact (show 0.29 ≤ limitAt z by unfold limitAt;split <;> norm_num).trans big.le
    have small := single_le_sum (f:=m) (fun j hj => hm j (mem_filter.mp hj).1)
      (mem_filter.mpr ⟨hi,on⟩)
    rw [sum_sub_distrib] at eq
    linarith only [small,eq,mass]
  by_cases has : ∃ i ∈ S, F i
  · obtain ⟨i,hi,fi⟩ := has
    rw [sum_eq_single_of_mem i hi,ite_eq_left (show off i ∧ limitAt z < b i from fi)]
    intro j hj ne
    exact ite_eq_right fun h => ne (unique hj h hi fi)
  rw [sum_eq_zero (fun i hi => ite_eq_right (fun h => has ⟨i,hi,h⟩))]
  exact add_nonneg nn (by positivity)

theorem sparse_price {z e ξ d : ℝ} (he : 0 ≤ e) (hi : e ≤ 0.312) (hz : 0 ≤ z) (hu : z ≤ 0.295)
    (hd : d ≤ e/2) (hm : ∀ i ∈ S, 0 ≤ m i) (hb : ∀ i ∈ S, m i ≤ b i)
    (hb' : ∀ i ∈ S, b i ≤ 1) (large : ∀ i ∈ S, ¬off i → 0.70 ≤ b i)
    (mass : ∑ i ∈ S.filter off, b i ≤ e+z)
    (loss : ∑ i ∈ S.filter off, (b i-m i) ≤ d) (all : ∑ i ∈ S, (b i-m i) ≤ ξ)
    (u v Y : ι → ℝ) (child : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ (Column.y:ℝ))
    (gain : ∀ i ∈ S, 0 ≤ v i ∧ 2*v i ≤ e)
    (pay : ∀ i ∈ S, 0 < b i → Payoff true 0.516 (b i) (v i+u i/2) (Y i)) :
    let a := needsCharge S off b
    (∑ i ∈ S, ω .mixed (b i)) - (ξ + (e/2-0.75*(e/2-d)))/2 -
      ((∑ i ∈ S, (costs true (b i) (u i) (v i) e - s0*v i + sideRate z (b i) a (off i)*v i)) +
        targetFee e z a) ≤ 3/4*cr .mixed*(∑ i ∈ S, m i*Y i) := by
  intro a
  let D := e/2-∑ i ∈ S.filter off, (b i-m i)
  have nn : 0 ≤ D := sub_nonneg.mpr (loss.trans hd)
  obtain ⟨side,price⟩ := sparse S off m b hi hu nn hm hb mass rfl (target_bounds he hz a).1
  have hit (i) (hiS : i ∈ S) := side_price he hi hz nn (hb' i hiS) (hm i hiS) (hb i hiS)
    (large i hiS) (side i hiS) (fun on high => show a from ⟨i,hiS,on,high⟩)
    (child i hiS).1 (child i hiS).2 (gain i hiS).1 (gain i hiS).2 (pay i hiS)
  have total := sum_le_sum hit
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← sum_div,← sum_div,
    ← sum_filter,← mul_sum] at total
  unfold D at price total
  unfold a
  linarith only [price,total,loss,all]

end Reservations.Exterior.Controls.Region
#print axioms Reservations.Exterior.Controls.Region.sparse_price
