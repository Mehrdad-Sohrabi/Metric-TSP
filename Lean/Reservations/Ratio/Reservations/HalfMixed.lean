import Reservations.MixedActual

/-!
# Half mixed prices, using the same regional maximum

In the half comparison the two tariffs use the same actual tree law.
The gain allocated to the region can be the larger score in either
comparison, with no new compatibility constraint.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 4000
variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P U : Shore n} (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x))

theorem half_mixed (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P ≤ 0.4) :
    let E := excess x P
    demandAt L .combined P ≤
      (Column.r0:ℝ)*(3/4*(cr .mixed/0.9661)*scoreAt L hx ν .combined P hp)+mixedBill E+
      tollAt L true P := by
  intro E
  have h0 := excess_nn hx P hP
  have h2 : excess x P < 2 := by linarith
  have hs : Stage.combined.allowed (excess x P) := he
  have hn := score_nn L hx ν hν h hP hp h2 hs
  have hQ := mul_nonneg mixedRate_nn (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4)
    (show 0 ≤ cr .mixed/0.9661 by norm_num [cr])) hn)
  have hA := demand_bound L hx h.1 .combined
  have hD := toll_nn L hx h true
  have hb := regular_paid L hx ν hν h hP hp he _ mixedRate_nn
  by_cases hy : E ≤ (Column.y:ℝ)
  · have hle := hy.trans mix_threshold.1
    obtain ⟨hj,hl⟩ := no_gap L hx ν hν h he hle
    dsimp only at hb
    rw [hj,hl,add_zero,add_zero,add_zero,← sub_sub] at hb
    by_cases low : E ≤ 0.020
    · have hq : demandAt L .combined P ≤
        3/4*(cr .mixed/0.9661)*(0.9661*Column.r0)*scoreAt L hx ν .combined P hp+
        earlyPrice E+tollAt L true P := early_sum L hx ν hν h hP hp low true
      rw [mixedBill,ite_eq_left low]
      have hmul : 0 ≤ (Column.r0:ℝ)*(3/4*(cr .mixed/0.9661)*scoreAt L hx ν .combined P hp) := hQ
      have hh : demandAt L .combined P ≤ 0.9661*((Column.r0:ℝ)*
          (3/4*(cr .mixed/0.9661)*scoreAt L hx ν .combined P hp))+earlyPrice E+tollAt L true P := by
        convert hq using 1 <;> ring
      linarith only [hmul,hh]
    rw [mixedBill,ite_eq_right low,ite_eq_left hy]
    have hq := spend_full ((scale_at h0 mixedRate_nn).mpr hle) hQ hb
    unfold s0 at hq
    linarith only [hq]
  · have hh := above_paid (lt_of_not_ge hy) he hA hD hQ (le_refl (0:ℝ))
      (no_gap L hx ν hν h he) (above_gap L hx ν hν h he) hb
    rwa [add_zero] at hh

theorem half_plain (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P ≤ (Column.y:ℝ)+0.0735) :
    let E := excess x P
    demandAt L .ordinary P ≤
      ((2-1/0.9661)*(Column.rH:ℝ))*(3/4*cr .first*scoreAt L hx ν .ordinary P hp)+
      φ*E+tollAt L false P := by
  intro E
  have h0 := excess_nn hx P hP
  have h1 : excess x P ≤ 1 := he.trans (by norm_num [Column.y])
  have h2 : excess x P < 2 := by linarith
  have hs : Stage.ordinary.allowed (excess x P) := h1
  have hn := score_nn L hx ν hν h hP hp h2 hs
  have hr : 0 ≤ (2-1/0.9661)*(Column.rH:ℝ) := by norm_num [Column.rH]
  have hQ := mul_nonneg hr (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4)
    (cr_pos .first)) hn)
  have hb := paid_plain L hx ν hν h hP hp h2 hs rfl _ hr
  rw [← sub_sub] at hb
  have hq := spend_full (half_scale h0 he) hQ hb
  unfold s0 at hq
  linarith only [hq]

theorem combined_max {X Y A B : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hA : A ≤ (Column.r0:ℝ)*(3/4*(cr .mixed/0.9661)*X))
    (hB : B ≤ ((2-1/0.9661)*(Column.rH:ℝ))*(3/4*cr .first*Y)) :
    ((Column.cStar:ℝ)*A+(Column.cQ:ℝ)*B)/2 ≤ (Column.extCost:ℝ)*max X Y := by
  let p := 3/4*(cr .mixed/0.9661)*(Column.r0:ℝ)
  let q := 3/4*cr .first*((2-1/0.9661)*(Column.rH:ℝ))
  have hp : 0 ≤ p := by norm_num [p,cr,Column.r0]
  have hq : 0 ≤ q := by norm_num [q,cr,Column.rH]
  have hc : 0 ≤ (Column.cStar:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.cStar)
  have hd : 0 ≤ (Column.cQ:ℝ) := by norm_num [Column.cQ]
  have hA1 : A ≤ p*X := by unfold p; convert hA using 1 <;> ring
  have hB1 : B ≤ q*Y := by unfold q; convert hB using 1 <;> ring
  have ha := mul_le_mul_of_nonneg_left
    (hA1.trans (mul_le_mul_of_nonneg_left (le_max_left X Y) hp)) hc
  have hb := mul_le_mul_of_nonneg_left
    (hB1.trans (mul_le_mul_of_nonneg_left (le_max_right X Y) hq)) hd
  have hs : ((Column.cStar:ℝ)*p+(Column.cQ:ℝ)*q)/2 ≤ Column.extCost := half_rate
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hs (hx.trans (le_max_left X Y))]

end Reservations.Exterior.Controls.Region.Stage
