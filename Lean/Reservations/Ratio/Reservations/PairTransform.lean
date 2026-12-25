import Reservations.PairHigh
import Reservations.GridLink
import Reservations.Rates

/-!
# Compressing the clipped price intervals
Subtracting u times the accumulated grid price from each clipped cost
leaves a monotone transform. This integrates the active-site penalties
over just the uncollapsed portions of the bands. The removed term is
recovered exactly from the LP-minus-tree grid defect.
-/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1300000

variable {n : ℕ} {c x : Vec n} (d : Bands c x) {a b : ℝ} {i : ℤ}

def base (b : ℝ) := b * Grid.phase (Column.mu:ℝ) (Grid.reduced b) d.u
def adjusted (b : ℝ) := Grid.clipped d.u b
def cumulative (b : ℝ) := Grid.accumulated d.u b
def compress (b : ℝ) := d.adjusted b - (Column.u:ℝ)*d.cumulative b

def scale : ℝ := 1 - (Column.u:ℝ) / (Column.rho:ℝ)
def ratio : ℝ := (Column.ds:ℝ)/(1+(Column.u:ℝ))

theorem mu_eq : (Column.mu:ℝ) = 1 + (Column.rho:ℝ) := by
  unfold Column.mu
  push_cast
  rfl

theorem scale_pos : 0 < scale := by norm_num [scale,Column.u,Column.rho]
theorem u_pos : 0 < (Column.u:ℝ) := by norm_num [Column.u]

theorem upper (j : ℤ) : d.s (j+1) = (Column.mu:ℝ) * d.s j := by
  rw [d.succ,factor]

theorem base_spec (hb : 0 < b) :
    ∃ j, d.base b = d.s j ∧ d.s j ≤ b ∧ b < d.s (j+1) := by
  have hs : d.u ∈ Set.Ioo 1 (Column.mu:ℝ) := by rw [← factor]; exact d.hu
  obtain ⟨j,h,h₁,h₂⟩ := Grid.predecessor hb hs
  have hh (k : ℤ) : d.u * (Column.mu:ℝ)^k = d.s k := by rw [mul_comm,s,factor]
  rw [hh] at h h₁ h₂
  exact ⟨j,h,h₁,h₂⟩

theorem base_eq (h : d.s i ≤ b) (h' : b < d.s (i+1)) :
    d.base b = d.s i := by
  obtain ⟨j,hj,hl,hu⟩ := d.base_spec ((d.positive _).trans_le h)
  have h1 := d.strict_price.lt_iff_lt.mp (hl.trans_lt h')
  have h2 := d.strict_price.lt_iff_lt.mp (h.trans_lt hu)
  have he : j = i := by omega
  exact hj.trans (congrArg d.s he)

theorem base_at (j : ℤ) : d.base (d.s j) = d.s j :=
  d.base_eq le_rfl (d.strict_price (by omega))

theorem base_zero : d.base 0 = 0 := by simp [base]

theorem base_band (hc : IsMetric c) (e : Label n) : d.base (c e) = d.band e := by
  unfold band
  split
  · rename_i h
    exact d.base_eq (d.index_spec e h).1 (d.index_spec e h).2
  · rename_i h
    rw [le_antisymm (le_of_not_gt h) (hc.nonneg e),d.base_zero]

theorem base_nonneg (hb : 0 ≤ b) : 0 ≤ d.base b := by
  rcases hb.eq_or_lt with h|h
  · rw [← h,d.base_zero]
  obtain ⟨j,hj,-⟩ := d.base_spec h
  rw [hj]
  exact (d.positive _).le

theorem base_gap (ha : 0 ≤ a) (hab : a ≤ b) :
    d.base a = d.base b ∨ (Column.mu:ℝ) * d.base a ≤ d.base b := by
  rcases ha.eq_or_lt with h|h
  · right
    rw [← h,d.base_zero,mul_zero]
    exact d.base_nonneg (ha.trans hab)
  obtain ⟨i,hi,hl,-⟩ := d.base_spec h
  obtain ⟨j,hj,-,hu⟩ := d.base_spec (h.trans_le hab)
  rw [hi,hj,← d.upper]
  have hlt := d.strict_price.lt_iff_lt.mp ((hl.trans hab).trans_lt hu)
  rcases eq_or_ne i j with he|he
  · exact .inl (congrArg _ he)
  · exact .inr (d.monotone (by omega))

theorem base_mono (ha : 0 ≤ a) (hab : a ≤ b) : d.base a ≤ d.base b := by
  rcases d.base_gap ha hab with h|h
  · exact h.le
  exact (le_mul_of_one_le_left (d.base_nonneg ha) (by norm_num [Column.mu,Column.rho])).trans h

theorem adjusted_eq (b : ℝ) :
    d.adjusted b = max b ((1 + (Column.u:ℝ)) * d.base b) := rfl

theorem adjusted_ge (b : ℝ) : b ≤ d.adjusted b := le_max_left _ _

theorem adjusted_mono (ha : 0 ≤ a) (hab : a ≤ b) : d.adjusted a ≤ d.adjusted b :=
  max_le_max hab (mul_le_mul_of_nonneg_left (d.base_mono ha hab) (by linarith [u_pos]))

theorem cumulative_eq (b : ℝ) : d.cumulative b = d.base b / (1 - 1/(Column.mu:ℝ)) := by
  unfold cumulative Grid.accumulated Grid.gridStep base
  ring

theorem compress_zero : d.compress 0 = 0 := by
  simp [compress,d.cumulative_eq,d.adjusted_eq,d.base_zero]

theorem floor_eq (b : ℝ) :
    (1 + (Column.u:ℝ))*b - (Column.u:ℝ)*(b / (1-1/(Column.mu:ℝ))) = scale*b := by
  norm_num [Column.mu,Column.rho,Column.u,scale]
  ring

theorem top_eq (b : ℝ) :
    (Column.mu:ℝ)*b - (Column.u:ℝ)*(b / (1-1/(Column.mu:ℝ))) =
      scale*((Column.mu:ℝ)*b) := by
  norm_num [Column.mu,Column.rho,Column.u,scale]
  ring

theorem compress_bounds (hb : 0 ≤ b) :
    scale*d.base b ≤ d.compress b ∧ d.compress b ≤ scale*((Column.mu:ℝ)*d.base b) := by
  have hb' : b ≤ (Column.mu:ℝ)*d.base b := by
    rcases hb.eq_or_lt with h|h
    · rw [← h,d.base_zero,mul_zero]
    obtain ⟨j,hj,-,hu⟩ := d.base_spec h
    rw [hj,← d.upper]
    exact hu.le
  unfold compress
  rw [d.cumulative_eq,← floor_eq,← top_eq,d.adjusted_eq]
  refine ⟨sub_le_sub_right (le_max_right _ _) _,sub_le_sub_right
    (max_le hb' (mul_le_mul_of_nonneg_right ?_ (d.base_nonneg hb))) _⟩
  norm_num [Column.u,Column.mu,Column.rho]

theorem compress_mono (ha : 0 ≤ a) (hab : a ≤ b) : d.compress a ≤ d.compress b := by
  rcases d.base_gap ha hab with h|h
  · unfold compress
    rw [d.cumulative_eq,d.cumulative_eq,h]
    exact sub_le_sub_right (d.adjusted_mono ha hab) _
  exact (d.compress_bounds ha).2.trans ((mul_le_mul_of_nonneg_left h scale_pos.le).trans
    (d.compress_bounds (ha.trans hab)).1)

theorem compress_at (j : ℤ) : d.compress (d.s j) = scale*d.s j := by
  have hh := le_mul_of_one_le_left (d.positive j).le (by linarith [u_pos] :
    1 ≤ 1 + (Column.u:ℝ))
  rw [compress,d.cumulative_eq,d.adjusted_eq,d.base_at,max_eq_right hh,floor_eq]

theorem compress_width (j : ℤ) :
    d.compress (d.s (j+1)) - d.compress (d.s j) = (Column.ds:ℝ) * d.s j := by
  rw [d.compress_at,d.compress_at,d.upper]
  norm_num [scale,Column.ds,Column.mu,Column.rho,Column.u]
  ring

theorem compress_edge (h : d.s i ≤ b) (h' : b < d.s (i+1)) :
    d.compress b = d.adjusted b - (Column.u:ℝ)*(d.s i/(1-1/(Column.mu:ℝ))) := by
  rw [compress,d.cumulative_eq,d.base_eq h h']

end Reservations.Bands
