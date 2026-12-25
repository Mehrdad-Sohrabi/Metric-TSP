import Reservations.CertCoordinates
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Interpolating the two moving trial probabilities

In hundredths, V is the lower mesh point of the shifted mean.
The pressure p and the price are piecewise affine in V+w. Moving w
along the edge of a unit grid cell keeps both w and V+w in a single
affine piece, even at the top boundary of the domain.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel
set_option maxHeartbeats 1200000

def OneCell (x y : ℝ) : Prop := ∃ m : ℕ, (m:ℝ) ≤ x ∧ x ≤ y ∧ y ≤ (m:ℝ)+1

theorem OneCell.width {x y : ℝ} (h : OneCell x y) : y - x ≤ 1 := by
  obtain ⟨m,lo,_,hi⟩ := h
  linarith

theorem OneCell.order {x y : ℝ} (h : OneCell x y) : x ≤ y := by
  obtain ⟨_,_,ord,_⟩ := h
  exact ord

theorem OneCell.cut {x y : ℝ} (h : OneCell x y) (j : ℕ) : y ≤ (j:ℝ) ∨ (j:ℝ) ≤ x := by
  obtain ⟨m,lo,_,hi⟩ := h
  rcases le_or_gt j m with hj|hj
  · exact .inr (le_trans (by exact_mod_cast hj : (j:ℝ) ≤ m) lo)
  · exact .inl (hi.trans (by exact_mod_cast Nat.succ_le_of_lt hj))

theorem floor200 {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 200) :
    ∃ a : ℕ, a < 200 ∧ (a:ℝ) ≤ w ∧ w ≤ (a:ℝ)+1 := by
  by_cases h : w < 200
  · exact ⟨⌊w⌋₊, by exact_mod_cast (Nat.floor_le hw).trans_lt h, Nat.floor_le hw,
      (Nat.lt_floor_add_one w).le⟩
  · exact ⟨199,by decide,by push_cast;linarith,by push_cast;linarith⟩

structure Coupled (V : ℕ) (u w x y : ℝ) : Prop where
  low : 0 ≤ y
  high : x ≤ 200
  mix : affL u x y = w
  wcell : OneCell y x
  pcell : OneCell ((V:ℝ)+x) ((V:ℝ)+1+y)
  bound : (V:ℝ)+1+y ≤ 300

theorem coupled_exists {V : ℕ} {u w : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hw : 0 ≤ w) (hw' : w ≤ 200) (hv : (V:ℝ)+u+w ≤ 300) :
    ∃ x y : ℝ, Coupled V u w x y := by
  obtain ⟨a,ha,hal,hah⟩ := floor200 hw hw'
  have ha' : (a:ℝ) + 1 ≤ 200 := by exact_mod_cast (by omega : a+1 ≤ 200)
  have ha₀ : (0:ℝ) ≤ a := Nat.cast_nonneg _
  by_cases h : u+w ≤ (a:ℝ)+1
  · let v := (w-a)/(1-u)
    have hp : 0 < 1-u := sub_pos.mpr hu'
    have hv₀ : 0 ≤ v := div_nonneg (sub_nonneg.mpr hal) hp.le
    have hv₁ : v ≤ 1 := (div_le_one hp).mpr (by linarith)
    have hV : V+a < 300 := by
      have : ((V+a:ℕ):ℝ) < 300 := by push_cast; linarith
      exact_mod_cast this
    have hV' : (V:ℝ)+a+1 ≤ 300 := by exact_mod_cast (by omega : V+a+1 ≤ 300)
    refine ⟨a+v,a,ha₀,by linarith,?_,⟨a,le_rfl,by linarith,by linarith⟩,
      ⟨V+a,by push_cast;linarith,by linarith,by push_cast;linarith⟩,by linarith⟩
    unfold affL v
    field_simp
    ring
  · let v := (u+w-a-1)/u
    have hv₀ : 0 ≤ v := div_nonneg (by linarith) hu.le
    have hv₁ : v ≤ 1 := (div_le_one hu).mpr (by linarith)
    have hV : V+a+1 < 300 := by
      have : ((V+a+1:ℕ):ℝ) < 300 := by push_cast; linarith
      exact_mod_cast this
    have hV' : (V:ℝ)+a+2 ≤ 300 := by exact_mod_cast (by omega : V+a+2 ≤ 300)
    refine ⟨a+1,a+v,by linarith,ha',?_,⟨a,by linarith,by linarith,le_rfl⟩,
      ⟨V+a+1,by push_cast;linarith,by linarith,by push_cast;linarith⟩,by linarith⟩
    unfold affL v
    field_simp
    ring

end Reservations.Exterior.CertKernel
