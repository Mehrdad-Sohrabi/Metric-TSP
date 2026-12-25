import Reservations.PathMarkPrice
import Reservations.PathDirectPrice

/-! # Paying an isolated edge's extra rank cost from its excess

Replace 0.106 times the height at each isolated incidence by just
0.06 times the excess. Testing the two endpoints of the equation
2 θ t + δ = D₀ suffices. -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}
open Paths.Direct

private def isoRate (k : ℚ) := (intercept k-0.333)/Paths.Price.D₀

private def isoTest (k : ℚ) : Prop :=
  0.856*Column.R ≤ 1.25*(slope k + 2*Column.theta*isoRate k) ∧
  0.856*Paths.Price.ν ≤ 1.25*(0.06+isoRate k) ∧
  isoRate k*Paths.Price.D₀+0.333 = intercept k

private instance (k : ℚ) : Decidable (isoTest k) := by unfold isoTest; infer_instance

private theorem iso_tests (x : Vec n) (V : Piece n) :
    ∃ k : ℚ, Test k ∧ isoTest k ∧ Incidence.paperPolicy.threshold (cutSum x V-2) = (k:ℝ) := by
  unfold Incidence.Policy.threshold
  split
  · exact ⟨Column.f,tests.1,by decide +kernel,rfl⟩
  split
  · exact ⟨Column.k0,tests.2.1,by decide +kernel,rfl⟩
  exact ⟨Column.fH,tests.2.2.1,by decide +kernel,rfl⟩

private theorem iso_linear {k : ℚ} (ok : isoTest k)
    {t δ u : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ δ)
    (hu : 1.25*u ≤ (Column.R:ℝ)*t+(Paths.Price.ν:ℝ)*δ)
    (line : 2*(Column.theta:ℝ)*t = (Paths.Price.D₀:ℝ)-δ) :
    0.856*u + 0.333 ≤ (intercept k:ℝ)+slope k*t + 0.06*δ := by
  have h₀ := (Rat.cast_le (K:=ℝ)).mpr ok.1
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr ok.2.1
  have h₂ := congrArg (fun r : ℚ => (r:ℝ)) ok.2.2
  push_cast at h₀ h₁ h₂
  norm_num at h₀ h₁ h₂
  linarith only [mul_le_mul_of_nonneg_right h₀ ht,mul_le_mul_of_nonneg_right h₁ hd,
    h₂,hu,congrArg (fun r : ℝ => (isoRate k:ℝ)*r) line]

private theorem iso_affine {k : ℚ} (hk : Test k) (ok : isoTest k)
    {t δ u e z : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ δ)
    (hu : 1.25*u ≤ (Column.R:ℝ)*t+(Paths.Price.ν:ℝ)*δ)
    (line : 2*(Column.theta:ℝ)*t = (Paths.Price.D₀:ℝ)-δ)
    (he : 0 ≤ e)
    (hz : 1-(Column.f:ℝ)-Column.theta-((k:ℝ)-Column.f)/2+(Column.theta:ℝ)*t+e/2 ≤ z) :
    0.856*u + 0.333 ≤ z + Paths.Global.hiRate*(((k:ℝ)-Column.f)*
      (z/(1-(k:ℝ)-Column.theta))-((k:ℝ)-Column.f)) + 0.06*δ := by
  have hp := iso_linear ok ht hd hu line
  have billed := mul_le_mul_of_nonneg_left hz (zero_le_one.trans (checked hk).1)
  have eq : z+Paths.Global.hiRate*(((k:ℝ)-Column.f)*(z/(1-(k:ℝ)-Column.theta))-((k:ℝ)-Column.f)) =
      (multiplier k:ℝ)*z-(Column.headMax:ℝ)*((k:ℝ)-Column.f) := by
    rw [rate_eq]
    unfold multiplier
    push_cast
    ring
  rw [eq]
  unfold intercept Paths.Direct.slope at hp
  push_cast at hp
  linarith only [hp,billed,mul_nonneg (zero_le_one.trans (checked hk).1) he]

theorem isolated_affine (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ q.marked J) (hv : V ∈ usable R.graph J U) :
    0.856*q.height J U + 0.333 ≤ min 1 (pairSum x U V)+markedExtra x U V +
      0.06*q.delta U (usable R.graph J U) := by
  have hd := (q.mark_delta hx hq hj hu).le
  rcases le_total 1 (pairSum x U V) with hz|hz
  · rw [min_eq_left hz]
    linarith only [hd,(q.height_range hx hq hj U).2,
      show (Column.ell:ℝ) ≤ 0.292 by norm_num [Column.ell],
      q.marked_extra_nn hx hq (mem_sdiff.mp (q.marked_source hj hu hv)).1]
  obtain ⟨k,hk,ok,test⟩ := iso_tests x V
  have hs : surcharge x V = (k:ℝ)-Column.f := by rw [surcharge,test]; rfl
  have hf : floor x V = 1-(k:ℝ)-Column.theta := by
    rw [floor,test]
    change 1-(Column.theta:ℝ)-(k:ℝ) = _
    ring
  have line := q.mark_eq U (usable R.graph J U)
  have eq : Schedule.D₀ = (Paths.Price.D₀:ℝ) := by
    unfold Schedule.D₀ Paths.Price.D₀
    push_cast
    rfl
  rw [eq] at line
  have mass := q.marked_mass hx hq hj hu hv
  rw [hs] at mass
  rw [markedExtra,boosted,hs,hf,min_eq_right hz]
  exact iso_affine hk ok (mem_filter.mp hu).2.2.2.2.le hd
    (q.height_bound hx hq hj hu).2 line
    (R.child_excess hx (q.final_sub (q.blocks.sub _ (mem_filter.mp hj).1 (mem_filter.mp hu).1))) mass

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.isolated_affine
