import Reservations.SpokeAdvanceActive

/-! Use the restricted losses in the physical multilevel tour and in the
averaging comparison. The completion price and all schedules stay fixed. -/
noncomputable section
namespace Reservations.Bands.Schedules.ContactFamily.Networks
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Spokes.Windows
open Incidence Incidence.Plan Incidence.Plan.Interleaved Spokes
set_option maxHeartbeats 2200000
variable {n k : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {T : Labels n} {F : ContactFamily P T} (B : Networks F)

def liveTotal := ∑ j : ↥F.levels, floorPrice d j.val *
  (B.net j).restricted.contribution (B.rows j).sites.card (B.rows j).charges

theorem live_comparison (e : Fin k ≃ F.Index) :
    B.forestPrice + B.liveTotal ≤ B.reductions + switchBonus (F.units e) (F.widthsAt e)
      (B.atTime ∘ e) := by
  rw [forestPrice,liveTotal,reductions,B.bonus_eq,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (floor_pos d j).le
  have nd := (B.net j).restricted_bound (B.timely j) (B.bounded j)
  have cnt : (B.removed j:ℝ) + B.represented j = (B.net j).forest.card := by
    exact_mod_cast B.count j
  have sn : (B.represented j:ℝ) ≤ (B.rows j).sites.card := by exact_mod_cast B.smaller j
  have small := mul_le_mul_of_nonneg_right sn (B.net j).width
  have widths : (∑ f ∈ (B.net j).forest, (1+(B.net j).premium f)) + (B.net j).room =
      ((B.net j).forest.card:ℝ)*(1+F.h j) := by
    rw [Network.room,← sum_add_distrib]
    rw [show (∑ f ∈ (B.net j).forest, (1+(B.net j).premium f+(F.h j-(B.net j).premium f))) =
        ∑ _ ∈ (B.net j).forest, (1+F.h j) by exact sum_congr rfl fun _ _ => by ring]
    rw [sum_const,nsmul_eq_mul]
  rw [← cnt] at widths
  unfold Network.contribution
  linarith only [small,nd,widths]


end Reservations.Bands.Schedules.ContactFamily.Networks

namespace Reservations.Bands.Schedules.ContactFamily.Networks
open TSPGap Finset Classical PriceIntervals RecursiveTSP RecursiveTSP.Price Spokes
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : Schedules d hx} {T : Labels n} {F : ContactFamily L T}
    (B : Networks F) (W : Realized L T)

theorem single_live_row (hc : IsMetric c) (hT : Greedy L.priorityKey T)
    {events : Finset ℝ} (P : Partition events) {a : PriceIntervals.Cell} (ha : a ∈ P.cells)
    (j : ↥F.levels) (v : ℝ) (D : PriceIntervals.Cell → ℝ) (sites : Finset (Fin L.m)) (I : Fin L.m → ℝ)
    (time : F.h j = cutoff a) (same : (B.rows j).sites = sites)
    (weight : ∀ i ∈ (B.rows j).sites, (B.rows j).weight i = I i)
    (loss : (B.net j).restricted.lost ≤ 1.10*D a + 0.55*v) :
    (∑ i ∈ sites, Spokes.rate L (d.s j) I i)*cutoff a + (∑ i ∈ sites, fixed L (d.s j) i) ≤
      2.70*(Windows.floorPrice d j*(B.net j).restricted.contribution (B.rows j).sites.card (B.rows j).charges) +
      (∑ i ∈ sites, Grid.spendable W i) + penalty (d.s j) v D a := by
  have h := cell_bound P ha
  have t := (B.rows j).funded W hc hT (time.symm ▸ h.1) (time.symm ▸ h.2)
  have af : (B.rows j).reward (F.h j) =
      (∑ i ∈ (B.rows j).sites, Spokes.rate L (d.s j) I i)*F.h j +
        ∑ i ∈ (B.rows j).sites, fixed L (d.s j) i :=
    row_affine (s := d.s j) (B.rows j) I weight
  rw [af, Rows.funds, same] at t
  have nn : 0 ≤ 2.70*Windows.floorPrice d j*F.h j/0.734 := by
    have h₁ := Windows.floor_pos d j
    have h₂ := (F.widths j j.property).1
    positivity
  rw [same,← time,penalty,← time]
  change _ ≤ _ + 2.70*Windows.floorPrice d j*F.h j/0.734*(1.10*D a+0.55*v)
  unfold Network.contribution Network.needed at t ⊢
  rw [Network.restricted_useful]
  linear_combination t + mul_le_mul_of_nonneg_left loss nn

theorem all_live_rows (hc : IsMetric c) (hT : Greedy L.priorityKey T)
    {events : Finset ℝ} (P : Partition events) {a : PriceIntervals.Cell} (ha : a ∈ P.cells)
    (J : Finset ℤ) (v : ℤ → ℝ) (D : ℤ → PriceIntervals.Cell → ℝ)
    (sites : ℤ → Finset (Fin L.m)) (I : ℤ → Fin L.m → ℝ)
    (levels : F.levels = J) (time : ∀ j ∈ F.levels, F.h j = cutoff a)
    (same : ∀ j, (B.rows j).sites = sites j)
    (weight : ∀ j, ∀ i ∈ (B.rows j).sites, (B.rows j).weight i = I j i)
    (loss : ∀ j : ↥F.levels, (B.net j).restricted.lost ≤ 1.10*D j a + 0.55*v j) :
    (∑ j ∈ J, ∑ i ∈ sites j, Spokes.rate L (d.s j) (I j) i)*cutoff a +
      (∑ j ∈ J, ∑ i ∈ sites j, fixed L (d.s j) i) ≤
      2.70*B.liveTotal + (∑ j ∈ J, ∑ i ∈ sites j, Grid.spendable W i) +
        ∑ j ∈ J, penalty (d.s j) (v j) (D j) a := by
  have row (j : ↥F.levels) := B.single_live_row W hc hT P ha j (v j) (D j) (sites j) (I j)
    (time _ j.property) (same j) (weight j) (loss j)
  have r := sum_le_sum (s := univ) fun j _ => row j
  simp only [sum_add_distrib,← sum_mul,← mul_sum] at r
  rw [← levels,← sum_coe_sort F.levels (fun j => ∑ i ∈ sites j, Spokes.rate L (d.s j) (I j) i),
    ← sum_coe_sort F.levels (fun j => ∑ i ∈ sites j, fixed L (d.s j) i),
    ← sum_coe_sort F.levels (fun j => ∑ i ∈ sites j, Grid.spendable W i),
    ← sum_coe_sort F.levels (fun j => penalty (d.s j) (v j) (D j) a)]
  exact r

end Reservations.Bands.Schedules.ContactFamily.Networks

namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2800000
set_option maxRecDepth 9500
variable {n m k : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {Q : Plan n m}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
local notation "ℱ" => family J A hh hc hT
local notation "ℬ" => networks J A hh hc hT
local notation "δ" => Windows.clipped d

variable {J A hh hc hT} {W : Realized L T} {Y : ℤ → Piece n → Labels n} {released : ℝ}

theorem Repriced.live_gain (R : Repriced J A hh hc hT W Y released) :
    (ℬ).liveTotal ≤ (ℱ).improvement W R.plan R.e ((ℬ).atTime ∘ R.e)
      (beforeRepairs R.extra) ((ℱ).edited Y) + released := by
  have p := R.paid
  unfold Paid netPrice at p
  unfold ContactFamily.improvement
  linarith only [p,(ℬ).live_comparison R.e]

end Reservations.Assembly.Discount.Cutoff

#print axioms Reservations.Bands.Schedules.ContactFamily.Networks.all_live_rows
#print axioms Reservations.Assembly.Discount.Cutoff.Repriced.live_gain
