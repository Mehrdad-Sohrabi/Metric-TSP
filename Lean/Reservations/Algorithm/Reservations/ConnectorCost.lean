import Reservations.Connectors
import Reservations.PairTransform

/-!
# Connector cost and the price of deactivation

The allowed mass is subtracted directly from the tested cut.
When a component can no longer be joined as planned, the off
choice pays both the required gain and the band width.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Attachments.Connectors
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 1600000
variable {n m k : ℕ} {c x d : Vec n} {P : Plan n m} {E : Attachments P k}
variable (C : Connectors E) {i : Fin k} {u z f r : ℝ}

def deficit (E : Attachments P k) (x : Vec n) (i : Fin k) (z : ℝ) :=
  1 + z + (cutSum x (E.U i)-2) - ∑ e ∈ E.S i, x e

theorem forbidden_eq (x : Vec n) (z : ℝ) (h : E.S i ⊆ cutEdges (E.U i)) :
    E.forbidden x i = 1-z+deficit E x i z := by
  rw [forbidden,sum_sdiff_eq_sub h,deficit]
  unfold cutSum
  ring

theorem cost_active (hx : x ∈ subtourLP n) (hi : i ∈ C.active)
    (h : E.S i ⊆ cutEdges (E.U i)) (hf : d (C.fixed i) ≤ u*(1+f))
    (hr : d (E.edge i) ≤ u*(1+r)) (hu : 0 ≤ u) (rr : 0 ≤ r)
    (hz : (Column.f:ℝ) ≤ z) (hd : deficit E x i z ≤ 0.145) :
    C.expense x d i ≤ d (C.pair i) + u*(1-z) + u*(1+deficit E x i z+f+r) := by
  have nn : 0 ≤ E.forbidden x i := sum_nonneg fun _ _ => hx.1 _
  have ze : 0.145 ≤ z := (by norm_num [Column.f] : (0.145:ℝ) ≤ Column.f).trans hz
  have ne : E.forbidden x i ≤ 1 := by
    rw [forbidden_eq x z h]
    linarith only [ze,hd]
  have rr' := mul_le_of_le_one_right (mul_nonneg hu rr) ne
  rw [expense,ite_eq_left hi,← show E.forbidden x i - 1 + z = deficit E x i z by
    rw [forbidden_eq x z h]; ring]
  linarith only [hf,rr',mul_le_mul_of_nonneg_right hr nn]

theorem cost_off (hx : x ∈ subtourLP n) (hi : i ∉ C.active)
    (hz : z ≤ (Column.f:ℝ)+0.0044) (hu : 0 ≤ u)
    (hf : d (C.fixed i) ≤ u*(1+Bands.ratio))
    (hr : d (C.pair i) ≤ u*(1+Bands.ratio))
    (bad : E.forbidden x i ≤ 0.063) :
    C.expense x d i + u*max 0.073 Bands.ratio ≤ u*(2-z) := by
  have nn : 0 ≤ E.forbidden x i := sum_nonneg fun _ _ => hx.1 _
  have hn : 0 ≤ 1+Bands.ratio := by
    norm_num [Bands.ratio,Column.ds,Column.rho,Column.u]
  have he := mul_le_mul hr bad nn (mul_nonneg hu hn)
  have t : (1+Bands.ratio)*1.063 + max 0.073 Bands.ratio ≤ 2-z := by
    have test : (1+Bands.ratio)*1.063 + max 0.073 Bands.ratio ≤ 2-((Column.f:ℝ)+0.0044) := by
      norm_num [Bands.ratio,Column.ds,Column.rho,Column.u,Column.f,max_def]
    exact test.trans (sub_le_sub_left hz _)
  rw [expense,ite_eq_right hi,C.off i hi]
  linarith only [he,hf,mul_le_mul_of_nonneg_left t hu]

end Reservations.Incidence.Plan.Attachments.Connectors
