import Reservations.SiteHeadDemand
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Full-table interpolation and the actual incoming shortfall (§§8 and 12)
The table is evaluated at the actual rational excess. This proves the
required bonus from the activation formula, without sampling the interval.
-/
namespace Reservations.Sites
set_option maxHeartbeats 2200000
set_option maxRecDepth 6900

theorem folded_min {ι : Type} {x : ι} (f : ι → ℚ) (a : ℚ) (xs : List ι) :
    xs.foldr (fun i r => min (f i) r) a ≤ a ∧
    (x ∈ xs → xs.foldr (fun i r => min (f i) r) a ≤ f x) := by
  induction xs with
  | nil => exact ⟨le_rfl,fun h => (List.not_mem_nil h).elim⟩
  | cons y ys ih =>
    rw [List.foldr_cons]
    refine ⟨(min_le_right ..).trans ih.1,fun h => ?_⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact min_le_left ..
    exact (min_le_right ..).trans (ih.2 h)

theorem full_interpolate {j : ℚ} (t H : ℚ) (hj : 0 ≤ j) (hj' : j < 0.24) :
    Fh t H ≤ t*j + γ*Low.coeff j*(H-3*j)/2 := by
  obtain ⟨r,hr,_,hlo,hhi,hlookup⟩ := Low.lookupHit headRows 0 j Low.complete hj hj'
  have hf : Fh t H ≤ min (Fterm t H r r.lo) (Fterm t H r r.hi) :=
    (folded_min (x := r) (fun w => min (Fterm t H w w.lo) (Fterm t H w w.hi))
      (0.240*t) headRows).2 hr
  rw [Low.coeff,hlookup]
  refine hf.trans ?_
  dsimp only [Fterm]
  rcases le_total 0 (t-3*γ*fullCoeff r/2) with hs|hs
  · refine (min_le_left ..).trans ?_
    linarith only [mul_nonneg hs (sub_nonneg.mpr hlo)]
  refine (min_le_right ..).trans ?_
  linarith only [mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hhi.le)]

theorem full_corner (t H : ℚ) : Fh t H ≤ 0.24*t := by
  rw [show (0.24:ℚ) = 0.240 by norm_num]
  exact (folded_min (x := (⟨0,0,0,0⟩ : HeadRow))
    (fun w => min (Fterm t H w w.lo) (Fterm t H w w.hi)) (0.240*t) headRows).1

theorem head_support {j : ℚ} (t H : ℚ) (ht : 0 ≤ t) (hj : 0 ≤ j) (hy : j ≤ y) :
    Fh t H ≤ t*j + γ/2*(φ*j + Low.coeff j*max 0 (H-(3+φ)*j)) := by
  obtain ⟨_,hw⟩ := Low.witness f j le_rfl (by decide +kernel) hj hy
  have hg : 0 ≤ γ := by decide +kernel
  have hφ : 0 ≤ φ := by decide +kernel
  have hh := mul_nonneg hφ hj
  have hn := mul_nonneg hw.fullLo (le_max_left (0:ℚ) (H-(3+φ)*j))
  by_cases hu : j < 0.24
  · refine (full_interpolate t H hj hu).trans ?_
    have he := mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) (H-(3+φ)*j)) hw.fullLo
    have hb := mul_le_mul_of_nonneg_right hw.fullHi hh
    have hc : Low.coeff j * (H-3*j) ≤ φ*j + Low.coeff j*max 0 (H-(3+φ)*j) := by
      linarith only [he,hb]
    linarith only [mul_le_mul_of_nonneg_left hc hg]
  refine (full_corner t H).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (not_lt.mp hu) ht,
    mul_nonneg hg (add_nonneg hh hn)]

end Reservations.Sites
