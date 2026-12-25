import Reservations.PathInterpolation
import Reservations.PathHeights

/-!
# Paying a direct edge at an actual marked endpoint
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual
open Paths.Direct
set_option maxHeartbeats 2300000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {U V : Piece n} {J : Finset (Piece n)}

theorem height_range (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) (U) :
    0 ≤ q.height J U ∧ q.height J U ≤ Column.ell := by
  by_cases hu : U ∈ q.marked J
  · obtain ⟨hh,he⟩ := q.height_bound hx hq hj hu
    have ht := (mem_filter.mp hu).2.2.2.2
    obtain ⟨r,hr,hr',h,_⟩ := height_le ht.le (q.mark_delta hx hq hj hu).le
      (q.mark_budget _ _) he
    have hp : (pivot:ℝ) ≤ Column.ell :=
      by exact_mod_cast (by decide +kernel : pivot ≤ Column.ell)
    refine ⟨hh,h.trans ?_⟩
    linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hr')]
  have he : 0 ≤ (Column.ell:ℝ) := by norm_num [Column.ell]
  rw [height,ite_eq_right hu]
  exact ⟨le_rfl,he⟩

theorem threshold_test (x : Vec n) (V : Piece n) :
    ∃ k : ℚ, Test k ∧ Incidence.paperPolicy.threshold (cutSum x V-2) = (k:ℝ) := by
  unfold Incidence.Policy.threshold
  split
  · exact ⟨Column.f,tests.1,rfl⟩
  split
  · exact ⟨Column.k0,tests.2.1,rfl⟩
  exact ⟨Column.fH,tests.2.2.1,rfl⟩

theorem marked_mass (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ q.marked J) (hv : V ∈ usable R.graph J U) :
    1-(Column.f:ℝ)-Column.theta-surcharge x V/2+
      (Column.theta:ℝ)*q.mark U (usable R.graph J U)+(cutSum x U-2)/2 ≤ pairSum x U V := by
  obtain ⟨hu,h,hl,_⟩ := mem_filter.mp hu
  have he := (mem_filter.mp (mem_sdiff.mp h).1).2.2.2.2.1
  have h₁ := (q.heavy hx hq (q.blocks.sub _ (mem_filter.mp hj).1) (mem_filter.mp hj).2 hu
    (q.only_neighbors hj hu h) he hl hv).1
  change 1-(Column.f:ℝ)-q.loss U-surcharge x V < pairSum x U V at h₁
  have h₂ := single_le_sum (f := surcharge x) (fun _ _ => surcharge_nn _) hv
  have h₃ : 2*(Column.theta:ℝ)*q.mark U (usable R.graph J U) =
      2*(Column.theta:ℝ)-(2*q.loss U+(cutSum x U-2)+∑ V ∈ usable R.graph J U, surcharge x V) := by
    unfold mark
    change 2*(Column.theta:ℝ)*(1-_/(2*(Column.theta:ℝ))) = _
    rw [mul_sub,mul_one,mul_div_cancel₀ _ (mul_pos (by norm_num : (0:ℝ) < 2)
      Paths.Direct.theta_pos).ne']
  linarith only [h₁,h₂,h₃]

theorem marked_source (hj : J ∈ q.cyclic) (hu : U ∈ q.marked J)
    (hv : V ∈ usable R.graph J U) : U ∈ q.sources V \ q.ordinary := by
  obtain ⟨hu,h,hl,_⟩ := mem_filter.mp hu
  obtain ⟨h,h'⟩ := mem_sdiff.mp h
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,hl,J,hj,hb,hu,hv⟩,h'⟩

end Reservations.Bands.Region.Schedule
