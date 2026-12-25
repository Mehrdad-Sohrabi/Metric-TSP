import Reservations.PathAdvanceStarLeaves

/-! # Direct prices at non-isolated marks in §6
Only isolated marks need the extra term in their height. At all other
marks the stronger affine price follows from the two endpoints. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}
open Paths.Direct

private def endTest (k : ℚ) : Prop :=
  0.333 ≤ intercept k ∧
  0.856*Column.ell + 0.333 ≤ intercept k + slope k*(Paths.Price.lp/Column.R)

private instance (k : ℚ) : Decidable (endTest k) := by unfold endTest; infer_instance

private theorem end_tests (x : Vec n) (V : Piece n) :
    ∃ k : ℚ, Test k ∧ endTest k ∧ Incidence.paperPolicy.threshold (cutSum x V-2) = (k:ℝ) := by
  unfold Incidence.Policy.threshold
  split
  · exact ⟨Column.f,tests.1,by decide +kernel,rfl⟩
  split
  · exact ⟨Column.k0,tests.2.1,by decide +kernel,rfl⟩
  exact ⟨Column.fH,tests.2.2.1,by decide +kernel,rfl⟩

private theorem end_affine {k : ℚ} (hk : Test k) (ok : endTest k)
    {t u e z : ℝ} (ht : 0 ≤ t) (hu : 1.25*u = (Column.R:ℝ)*t) (hl : u ≤ Column.ell)
    (he : 0 ≤ e)
    (hz : 1-(Column.f:ℝ)-Column.theta-((k:ℝ)-Column.f)/2+(Column.theta:ℝ)*t+e/2 ≤ z) :
    0.856*u + 0.333 ≤ z + Paths.Global.hiRate*(((k:ℝ)-Column.f)*
      (z/(1-(k:ℝ)-Column.theta))-((k:ℝ)-Column.f)) := by
  have h₀ := (Rat.cast_le (K:=ℝ)).mpr ok.1
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr ok.2
  push_cast at h₀ h₁
  norm_num at h₀ h₁
  let r := (Column.R:ℝ)*t/Paths.Price.lp
  have hr : 0 ≤ r := div_nonneg (mul_nonneg r_pos.le ht) lp_pos.le
  have hr' : r ≤ 1 := by
    apply (div_le_one lp_pos).mpr
    rw [← hu, Paths.Price.lp]
    push_cast
    linarith only [hl]
  have hrel : r*(Column.ell:ℝ) = u := by
    unfold r
    rw [← hu, Paths.Price.lp]
    push_cast
    have hp : 0 < (Column.ell:ℝ) := by norm_num [Column.ell]
    field_simp
  have ht' : r*((Paths.Price.lp:ℝ)/Column.R) = t := by
    have h := r_pos
    have h' := lp_pos
    unfold r
    field_simp
  have hp : 0.856*u + 0.333 ≤ (intercept k:ℝ)+slope k*t := by
    linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hr'),
      mul_le_mul_of_nonneg_left h₁ hr, hrel, congrArg (fun a : ℝ => (slope k:ℝ)*a) ht']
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

theorem nonisolated_affine (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ q.marked J) (hi : U ∉ q.isolates J) (hv : V ∈ usable R.graph J U) :
    0.856*q.height J U + 0.333 ≤ min 1 (pairSum x U V)+markedExtra x U V := by
  have h := q.height_range hx hq hj U
  rcases le_total 1 (pairSum x U V) with hz|hz
  · rw [min_eq_left hz]
    linarith only [h.2,show (Column.ell:ℝ) ≤ 0.292 by norm_num [Column.ell],
      q.marked_extra_nn hx hq (mem_sdiff.mp (q.marked_source hj hu hv)).1]
  obtain ⟨k,hk,ok,test⟩ := end_tests x V
  have hd : surcharge x V = (k:ℝ)-Column.f := by rw [surcharge,test]; rfl
  have hf : floor x V = 1-(k:ℝ)-Column.theta := by
    rw [floor,test]
    change 1-(Column.theta:ℝ)-(k:ℝ) = _
    ring
  have no : ¬(q.active J ∧ q.isolate J U) := fun a =>
    hi (mem_filter.mpr ⟨q.mark_terminal_base J hu,a.2⟩)
  have eq : 1.25*q.height J U = (Column.R:ℝ)*q.mark U (usable R.graph J U) := by
    rw [height,ite_eq_left hu,ite_eq_right no,add_zero,mul_div_cancel₀ _ (by norm_num : (1.25:ℝ) ≠ 0)]
  have mass := q.marked_mass hx hq hj hu hv
  rw [hd] at mass
  rw [markedExtra,boosted,hd,hf,min_eq_right hz]
  exact end_affine hk ok (mem_filter.mp hu).2.2.2.2.le eq h.2
    (R.child_excess hx (q.final_sub (q.blocks.sub _ (mem_filter.mp hj).1 (mem_filter.mp hu).1))) mass

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.nonisolated_affine
