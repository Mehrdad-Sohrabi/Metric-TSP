import Reservations.PathIncidenceFunds

/-!
# Lemma 6.2, the articulation allowance V_a

The charge is drawn at w only if n ≥ 2 complex blocks meet there.
The first two copies fit in the leaf allowance. Every further copy
uses at most half a unit in the block count.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Exposure
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {U : Piece n}

def complexAt (U : Piece n) := (q.memberOf U).filter fun J => J ∈ q.cyclic ∧ q.complex J

def unitVa (x : Vec n) (U : Piece n) : ℝ :=
  min (Paths.Price.eps:ℝ) (((Paths.Price.eps:ℝ)/Column.f)*(cutSum x U-2)/2)

def drawVa (U : Piece n) : ℝ :=
  if 2 ≤ (q.complexAt U).card then ((q.complexAt U).card:ℝ) * unitVa x U else 0

def localVa := ∑ U ∈ q.final, q.drawVa U

theorem pos_R : (0:ℝ) < Column.R := by exact_mod_cast (by decide +kernel : 0 < Column.R)

theorem unitVa_small : 2*unitVa x U ≤ (Column.R:ℝ) := by
  have he : 2*(Paths.Price.eps:ℝ) ≤ Column.R := by
    exact_mod_cast (by decide +kernel : 2*Paths.Price.eps ≤ Column.R)
  exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) he

theorem unitVa_leaf (hx : x ∈ subtourLP n) (hu : U ∈ q.final) :
    2*unitVa x U ≤ (Column.R:ℝ)*leafAllowance x U := by
  have he : 2*((Paths.Price.eps:ℝ)/Column.f) ≤ Column.R := by
    exact_mod_cast (by decide +kernel : 2*(Paths.Price.eps/Column.f) ≤ Column.R)
  rw [leafAllowance,mul_min_of_nonneg _ _ pos_R.le,mul_one]
  refine le_min unitVa_small ?_
  have h : unitVa x U ≤ ((Paths.Price.eps:ℝ)/Column.f)*(cutSum x U-2)/2 := min_le_right _ _
  linarith only [h,mul_le_mul_of_nonneg_right he (R.child_excess hx (q.final_sub hu))]

theorem drawVa_nn (hx : x ∈ subtourLP n) (hu : U ∈ q.final) : 0 ≤ q.drawVa U := by
  have hp : (0:ℝ) ≤ Paths.Price.eps := by exact_mod_cast (by decide +kernel : 0 ≤ Paths.Price.eps)
  have hf : (0:ℝ) ≤ Column.f := by exact_mod_cast (by decide +kernel : 0 ≤ Column.f)
  rw [drawVa]
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (le_min hp
      (div_nonneg (mul_nonneg (div_nonneg hp hf) (R.child_excess hx (q.final_sub hu))) (by norm_num)))
  exact le_rfl

theorem drawVa_zero (hu : U ∉ q.joints) (hf : U ∈ q.final) : q.drawVa U = 0 := by
  have hn : ¬ 2 ≤ (q.complexAt U).card := fun h => hu (mem_filter.mpr
    ⟨hf,h.trans (card_le_card (filter_subset _ _))⟩)
  exact ite_eq_right hn

theorem drawVa_half (h : 2 ≤ (q.complexAt U).card) :
    q.drawVa U / (Column.R:ℝ) ≤ ((q.complexAt U).card:ℝ) / 2 := by
  rw [drawVa,ite_eq_left h,div_le_iff₀ pos_R]
  linarith only [mul_le_mul_of_nonneg_left (unitVa_small (x := x) (U := U))
    (Nat.cast_nonneg (α := ℝ) (q.complexAt U).card)]

theorem drawVa_limit (hx : x ∈ subtourLP n) (hu : U ∈ q.joints)
    (h : 2 ≤ (q.complexAt U).card) :
    q.drawVa U / (Column.R:ℝ) ≤ ((q.complexAt U).card:ℝ) - 2 + q.incidenceFunds U := by
  have hn : (2:ℝ) ≤ (q.complexAt U).card := by exact_mod_cast h
  have hs : unitVa x U ≤ (Column.R:ℝ) := by linarith only [unitVa_small (x := x) (U := U),pos_R]
  rw [drawVa,ite_eq_left h,div_le_iff₀ pos_R]
  linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hn),
    q.unitVa_leaf hx (mem_filter.mp hu).1,
    mul_le_mul_of_nonneg_left (q.funds_joint hx hu) pos_R.le]

end Reservations.Bands.Region.Schedule
