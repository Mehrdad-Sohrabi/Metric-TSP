import Reservations.MixedSum
import Reservations.MixedPrice

/-!
# The actual mixed comparison

The small and medium cases use the adjusted multiplier. The upper
case retains the selective deductions. The proof also supplies the
unadjusted score used when half of each tariff is needed.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P U : Shore n} (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x))

include hx in
theorem no_gap (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (he : excess x P ≤ 0.4) (hy : excess x P ≤ threshold (Column.r0:ℝ)) :
    gapJ L ν P = 0 ∧ gapL L P = 0 := by
  have hh (U) (hU : U ∈ listAt L P) := mixed_no_gap (z:=share P x U) (h.2.2.2 U hU)
    (touched L hx ν hν h (by linarith : excess x P < 2) U hU).2 hy
  exact ⟨sum_eq_zero fun U hu => (hh U hu).1,sum_eq_zero fun U hu => (hh U hu).2⟩

include hx in
theorem above_gap (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (he : excess x P ≤ 0.4) (hy : threshold (Column.r0:ℝ) ≤ excess x P) :
    let B := 2+excess x P-demandAt L .combined P
    let z := excess x P-threshold (Column.r0:ℝ)
    gapJ L ν P ≤ B*z/2 ∧ gapL L P ≤ 0.29*z*B := by
  intro B z
  have hh (U) (hU : U ∈ listAt L P) := mixed_gap (z:=share P x U) (h.2.2.2 U hU)
    (touched L hx ν hν h (by linarith : excess x P < 2) U hU).2 hy
  have hm : (∑ U ∈ listAt L P, (share P x U - ω .mixed (share P x U))) ≤ B := by
    rw [sum_sub_distrib]
    exact sub_le_sub (all_shares L hx h.1) le_rfl
  have hz : 0 ≤ z := sub_nonneg.mpr hy
  constructor
  · refine le_trans (sum_le_sum (fun U hu => (hh U hu).1)) ?_
    rw [← sum_div,← sum_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm hz) (by norm_num)
  · refine le_trans (sum_le_sum (fun U hu => (hh U hu).2)) ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 0.29*z)

theorem regular_paid (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P ≤ 0.4) (r : ℝ) (hr : 0 ≤ r) :
    let E := excess x P
    Score.scale r E*(demandAt L .combined P-E/2-
      (s0*E+tollAt L true P+gapJ L ν P+gapL L P+0)) ≤
      r*(3/4*(cr .mixed/0.9661)*scoreAt L hx ν .combined P hp) := by
  intro E
  have h2 : excess x P < 2 := by linarith
  have hs : Stage.combined.allowed (excess x P) := he
  have hq := gained L hx ν hν h hP hp h2 hs
  have h0 := excess_nn hx P hP
  obtain ⟨hj,hl⟩ := gap_nn L hx ν h
  have ht := toll_nn L hx h true
  have hn : 0 ≤ s0*E+tollAt L true P+gapJ L ν P+gapL L P+0 :=
    by unfold E; linarith only [ht,hj,hl,mul_nonneg (by norm_num [s0,φ] : 0 ≤ s0) h0]
  apply substitute h0 h2.le (show 2+E-exitMean x ν P ≤ E/2 by
      unfold E; linarith only [(attachment_interval hx ν hν P hP h2).1])
    (demand_bound L hx h.1 .combined) hn _ r hr
  rw [add_zero,add_assoc (s0*E+_)]
  exact hq

theorem selective_paid (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P ≤ 0.4) :
    let E := excess x P
    Score.scale (Column.r0:ℝ) E*(demandAt L .combined P-E/2-
      (s0*E+tollAt L true P+gapJ L ν P+gapL L P+added L P)) ≤
      (Column.r0:ℝ)*(3/4*cr .mixed*scoreAt L hx ν .combined P hp) := by
  intro E
  have h2 : excess x P < 2 := by linarith
  have h0 := excess_nn hx P hP
  obtain ⟨hj,hl⟩ := gap_nn L hx ν h
  have ht := toll_nn L hx h true
  have hn : 0 ≤ s0*E+tollAt L true P+gapJ L ν P+gapL L P+added L P :=
    by unfold E; linarith only [ht,hj,hl,(added_bounds L hx h.1).1,
      mul_nonneg (by norm_num [s0,φ] : 0 ≤ s0) h0]
  exact substitute h0 h2.le (show 2+E-exitMean x ν P ≤ E/2 by
      unfold E; linarith only [(attachment_interval hx ν hν P hP h2).1])
    (demand_bound L hx h.1 .combined) hn (selective_sum L hx ν hν h hP hp he) _ mixedRate_nn

theorem mixed_payment (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P ≤ 0.4) :
    let E := excess x P
    demandAt L .combined P ≤
      (Column.r0:ℝ)*(3/4*cr .mixed*scoreAt L hx ν .combined P hp)+mixedBill E+
      mixedExtra E (added L P)+tollAt L true P := by
  intro E
  have h0 := excess_nn hx P hP
  have h2 : excess x P < 2 := by linarith
  have hs : Stage.combined.allowed (excess x P) := he
  have hn := score_nn L hx ν hν h hP hp h2 hs
  have hQ := mul_nonneg mixedRate_nn (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4)
    (cr_pos .mixed)) hn)
  have hA := demand_bound L hx h.1 .combined
  have hD := toll_nn L hx h true
  by_cases low : E ≤ 0.020
  · have hq : demandAt L .combined P ≤
       3/4*(cr .mixed/0.9661)*(0.9661*Column.r0)*scoreAt L hx ν .combined P hp+
       earlyPrice E+tollAt L true P := early_sum L hx ν hν h hP hp low true
    rw [mixedBill,ite_eq_left low,mixedExtra,ite_eq_left (by linarith : E ≤ 0.24)]
    convert hq using 1 <;> ring
  by_cases hy : E ≤ (Column.y:ℝ)
  · obtain ⟨hj,hl⟩ := no_gap L hx ν hν h he (hy.trans mix_threshold.1)
    have hb := regular_paid L hx ν hν h hP hp he (0.9661*Column.r0) (by norm_num [Column.r0])
    dsimp only at hb
    rw [hj,hl,add_zero,add_zero,add_zero] at hb
    apply middle_paid (lt_of_not_ge low) hy hA hD hQ
    convert hb using 1 <;> ring
  · have hy' := lt_of_not_ge hy
    have h24 : 0.24 < E := lt_trans (by norm_num [Column.y]) hy'
    rw [mixedExtra,ite_eq_right (not_le_of_gt h24),ite_eq_right hy]
    exact above_paid hy' he hA hD hQ (added_bounds L hx h.1).1
      (no_gap L hx ν hν h he) (above_gap L hx ν hν h he)
      (selective_paid L hx ν hν h hP hp he)

end Reservations.Exterior.Controls.Region.Stage
