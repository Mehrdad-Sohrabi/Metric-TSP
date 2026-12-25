import Reservations.CloudWallMargin

/-! The mixed price has a smaller shift coefficient at very high shares.
Use this for the incoming charge as well as the fixed child credit. -/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset Score
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 5500

def poleRate (b : ℝ) := s0 - 0.107 + min 0.107 (1.85*(1-b))

theorem pole_bounds {b : ℝ} (hb : b ≤ 1) : 0 ≤ poleRate b ∧ poleRate b ≤ s0 := by
  have h : 0.107 ≤ s0 := by norm_num [s0,φ]
  unfold poleRate
  exact ⟨add_nonneg (sub_nonneg.mpr h) (le_min (by norm_num) (by linarith)),
    by linarith only [min_le_left (0.107:ℝ) (1.85*(1-b))]⟩

private theorem tall_drop {b : ℝ} (hb : 0.94 < b) (hb' : b ≤ 1)
    (j : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    cr .mixed*b*potential true b 0.516 (x-t) j ≤
      cr .mixed*b*potential true b 0.516 x j+1.85*(1-b)*t := by
  obtain ⟨u,v,w⟩ := high_limits (mix:=true) (e:=0.516) (by norm_num [Admissible]) hb hb'
  have r : dropRate true b 0.516 ≤ 0.23 := by
    unfold dropRate δ Λ
    linarith only [u,v,w]
  have z0 : 0 ≤ b := by linarith
  have k := mul_le_mul_of_nonneg_left r (show 0 ≤ (3:ℝ)/4*cr .mixed*b from
    mul_nonneg (mul_nonneg (by norm_num) (cr_pos _)) z0)
  have bd : (3/4*cr .mixed*b)*dropRate true b 0.516 ≤ 1.85 := by
    unfold cr at k ⊢
    linarith only [k,hb']
  have h := mul_le_mul_of_nonneg_right bd (mul_nonneg (sub_nonneg.mpr hb') ht)
  unfold dropRate at h
  simp only [potential,ite_eq_right (show ¬ b ≤ 0.934 by linarith),Score.highBound]
  linarith only [h]

theorem tall_shift {b u v E Y : ℝ} (hb : 0.70 ≤ b) (hb' : b ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : 2*v ≤ E) (hx : v+u/2 ≤ maxX .mixed)
    (p : Payoff true 0.516 b (v+u/2) Y) :
    ω .mixed b - (costs true b u v E - s0*v + poleRate b*v) ≤ 3/4*cr .mixed*b*Y := by
  have hb0 : 0 < b := by linarith
  rcases le_or_gt b 0.94 with h|h
  · have eq : poleRate b = s0 := by
      rw [poleRate,min_eq_left (by linarith)]; ring
    have nil : surcharge b = 0 := by rw [surcharge_cases];split_ifs <;> linarith
    rw [eq,sub_add_cancel]
    simpa only [nil,add_zero] using selective_child hb0 hb' hu hv hv' hx p
  have sml : 1.85*(1-b) ≤ poleRate b ∨ poleRate b = s0 := by
    unfold poleRate
    rcases le_total (1.85*(1-b)) 0.107 with k|k
    · rw [min_eq_right k];left;linarith only [show 0.107 ≤ s0 by norm_num [s0,φ]]
    rw [min_eq_left k];right;ring
  rcases sml with k|k
  case inr =>
    have nil : surcharge b = 0 := by rw [surcharge_cases];split_ifs <;> linarith
    rw [k,sub_add_cancel]
    simpa only [nil,add_zero] using selective_child hb0 hb' hu hv hv' hx p
  let d := min u (Column.fixed:ℝ)
  have d0 : 0 ≤ d := le_min hu (by norm_num [Column.fixed])
  have d1 : d ≤ u := min_le_left _ _
  have ud : u = max 0 (u-Column.fixed)+d := by
    unfold d
    rcases le_total u (Column.fixed:ℝ) with m|m
    · rw [max_eq_left (sub_nonpos.mpr m),min_eq_left m,zero_add]
    · rw [max_eq_right (sub_nonneg.mpr m),min_eq_right m,sub_add_cancel]
  have t : 0 ≤ v+d/2 := by positivity
  obtain ⟨j,mj,hj⟩ := p
  have s : v+u/2-(v+d/2) ≤ v+u/2 := by linarith only [t]
  have base := mixed_scalar hb0 hb' (by linarith : 0 ≤ v+u/2-(v+d/2))
    (s.trans hx) (two:=false) (by simp [applies]) (mem_Icc.mp mj).1 (mem_Icc.mp mj).2
  obtain ⟨fa,ca⟩ := mixed_cap h
  simp only [demand,Bool.false_eq_true,ite_false,fa,ca,zero_mul,add_zero,one_mul] at base
  rw [← reduced_true] at base
  have hit := base.trans (tall_drop h hb' j _ t)
  have tj := mul_le_mul_of_nonneg_left hj (mul_nonneg (cr_pos .mixed) hb0.le)
  have jm := mul_le_mul_of_nonneg_left
    (max_le_max (le_refl (0:ℝ)) (sub_le_sub s (le_refl pivot))) (j_nonneg b)
  have zero : charge true b = 0 := by
    unfold charge chargeL
    simp only [ite_true]
    split_ifs <;> first | rfl | exfalso; linarith
  have ht : s0 ≤ 2*(Column.toll:ℝ) := by norm_num [s0,φ,Column.toll]
  have right : s0*u/2 ≤ (Column.toll:ℝ)*max 0 (u-Column.fixed)+s0*d/2 := by
    linarith only [mul_le_mul_of_nonneg_right ht (le_max_left 0 (u-Column.fixed)),
      congrArg (fun a => s0*a) ud]
  have w : 1.85*(1-b) ≤ min s0 (2.5*(1-b)) :=
    le_min (k.trans (pole_bounds hb').2) (by linarith only [hb'])
  unfold reduced at hit
  unfold costs fee
  simp only [zero,lt_self_iff_false,ite_false,zero_mul,ite_true] at hit ⊢
  linarith only [jm,tj,hit,right,mul_le_mul_of_nonneg_right k hv,
    mul_le_mul_of_nonneg_right w d0]

end Reservations.Exterior.Controls.Region
#print axioms Reservations.Exterior.Controls.Region.tall_shift
