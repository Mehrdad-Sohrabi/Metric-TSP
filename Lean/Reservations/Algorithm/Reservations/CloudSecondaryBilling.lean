import Reservations.SpokeAdvanceClassBilling

/-! The saving is available for each class reduction even if the discarded
link has a small price. The purchase is made on the new classes. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Quotient.Purchase
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 1600000
set_option maxRecDepth 8200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {W : Realized L T} {G : Grouping L i} {D : Slot L i} {Y : Labels n}
  (P : Purchase W G D Y)

include P in
theorem premium_refund (hc : IsMetric c) {k : ℕ}
    (count : (bought D Y).card + k ≤ (old L T i).card) :
    (∑ e ∈ bought D Y, Windows.clipped d e) - D.saving +
      1.07204 * unitAt L i * k ≤
      (∑ e ∈ old L T i, Windows.clipped d e) - forfeited W i +
        (W.balance i + W.unspent i) := by
  have u := (Windows.floor_pos d (L.site i).level).le
  have st : 1.07204 * unitAt L i ≤ top L i := by
    rw [top,mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num [Bands.ratio,Column.ds,Column.u,Column.rho]) u
  have pos : 0 ≤ top L i := (mul_nonneg (by norm_num) u).trans st
  have nk : (k:ℝ) ≤ ((old L T i).card:ℝ) - (bought D Y).card := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast count
  have fee := mul_le_mul st nk (Nat.cast_nonneg k) pos
  have inc := mul_nonneg (mul_nonneg u
    (show 0 ≤ 1 - 2*Bands.ratio by norm_num [Bands.ratio,Column.ds,Column.u,Column.rho]))
    (sub_nonneg.mpr P.improved)
  change 0 ≤ unitAt L i * _ * _ at inc
  linarith only [P.price_bound hc,fee,inc]

end Reservations.Assembly.Discount.Cutoff.Quotient.Purchase
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.Purchase.premium_refund

