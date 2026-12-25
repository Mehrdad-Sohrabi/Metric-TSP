import Reservations.SiteTodayCost
import Reservations.SiteLimits
/-!
# Paying for the first omission at every represented site (§11)

An injective assignment of actual omitted labels pays one full unit
for each represented site. The saving forfeited at that site is
covered by the site's own toll. This leaves a separate debit only
for the difference between the forest size and its represented count.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 3100000
set_option maxRecDepth 9700
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (W : Realized L T)

def unitAt (L : d.Schedules hx) (i : Fin L.m) := Windows.floorPrice d (L.site i).level

include hh in
theorem toll_nonneg (i : Fin L.m) : 0 ≤ Rows.toll L h i := by
  have rat : 0 ≤ Bands.ratio := by norm_num [Bands.ratio,Column.ds,Column.rho,Column.u]
  exact add_nonneg (add_nonneg (L.nonnegative i).1 rat)
    (mul_nonneg hh.1.le (le_max_left _ _))

include hh in
theorem toll_pays (i : Fin L.m) : forfeited W i ≤ unitAt L i * Rows.toll L h i := by
  obtain ⟨lo,up,_,_⟩ := W.limits_prices i
  have u : 0 < unitAt L i := Windows.floor_pos d _
  have price : unitAt L i ≤ d.adjusted (c (W.plan.alt i)) :=
    (d.adjusted_window (W.repair_window i).1 (W.repair_window i).2).1
  have nn : 0 ≤ 1 - (L.trial i).z := by
    rw [← W.rate i,Plan.rate,sub_sub_cancel]
    exact sum_nonneg fun _ _ => hx.1 _
  have cover := mul_le_mul_of_nonneg_left (le_min lo price) nn
  have extra := mul_nonneg u.le (mul_nonneg hh.1.le
    (le_max_left (0:ℝ) (((L.step i).increase (L.site i):ℝ)-1)))
  rw [forfeited,Slot.original_save,W.rate]
  refine (min_le_left _ _).trans ?_
  change d.adjusted (c (W.plan.a i)) ≤ unitAt L i * (1+Bands.ratio) at up
  unfold save Windows.clipped Rows.toll
  change (1-(L.trial i).z) * unitAt L i ≤ _ at cover
  linarith only [cover,up,extra]

theorem group_used (p : Fin L.m → ℝ) :
    (∑ i ∈ used J A hh, p i) = ∑ j ∈ J, ∑ i ∈ usedAt (A j) hh, p i := by
  apply sum_biUnion
  intro i _ j _ ne
  exact disjoint_left.mpr fun _ ha hb =>
    ne ((used_level A hh ha).symm.trans (used_level A hh hb))

theorem group_units :
    (∑ i ∈ used J A hh, unitAt L i) = ∑ j ∈ J, Windows.floorPrice d j * (A j).represented hh := by
  rw [group_used]
  refine sum_congr rfl fun j _ => ?_
  have eq : (∑ i ∈ usedAt (A j) hh, unitAt L i) =
      ∑ _ ∈ usedAt (A j) hh, Windows.floorPrice d j :=
    sum_congr rfl fun i hi => by rw [unitAt,used_level A hh hi]
  rw [eq,sum_const,nsmul_eq_mul,mul_comm]
  rfl

variable [NeZero n]
local notation "ℱ" => family J A hh hc hT
local notation "ℬ" => networks J A hh hc hT

theorem covered_savings :
    (∑ i ∈ used J A hh, forfeited W i) ≤
      ∑ j : ↥(ℱ).levels, Windows.floorPrice d j.val * ((ℬ).rows j).charges := by
  have lev : (ℱ).levels = J := rfl
  rw [group_used]
  change _ ≤ ∑ j : ↥J, Windows.floorPrice d j.val * ((bundle J A hh hc hT j).row.charges)
  rw [← sum_coe_sort J (fun j => ∑ i ∈ usedAt (A j) hh, forfeited W i)]
  refine sum_le_sum fun j _ => ?_
  have sub : usedAt (A j) hh ⊆ (A j).P.sites := by
    intro i hi
    obtain ⟨e,he,_,rfl⟩ := (used_iff A hh).mp hi
    exact ((A j).P.mem_contacts.mp he).1
  rw [Rows.charges,(bundle J A hh hc hT j).sites,mul_sum]
  refine le_trans (b:=∑ i ∈ usedAt (A j) hh, Windows.floorPrice d j * Rows.toll L h i)
    (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sub ?_)
  · intro i hi
    have pay := toll_pays hh W i
    rwa [unitAt,used_level A hh hi] at pay
  exact fun i _ _ => mul_nonneg (Windows.floor_pos d _).le (toll_nonneg hh i)

include hc hT W in
theorem first_omissions :
    (∑ i ∈ used J A hh, unitAt L i) ≤
      ∑ e ∈ omittedLinks J A h T, Windows.clipped d e := by
  choose! lab tree drop using fun i (hi : i ∈ used J A hh) => bypass_exists J A hh hT W hi
  have sub : (used J A hh).image lab ⊆ omittedLinks J A h T := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨tree _ hi,i,drop _ hi⟩
  have inj : Set.InjOn lab (↑(used J A hh) : Set (Fin L.m)) := by
    intro i hi j hj eq
    exact Fin.ext (Nat.succ.inj ((drop _ hi).1.symm.trans ((congrArg L.stage eq).trans (drop _ hj).1)))
  have big := sum_le_sum_of_subset_of_nonneg (f:=Windows.clipped d) sub
    (fun e _ _ => (hc.nonneg e).trans (d.adjusted_ge _))
  rw [sum_image inj] at big
  refine le_trans (sum_le_sum ?_) big
  intro i hi
  have band := d.band_eq.mp (L.stage_spec (drop _ hi).1).1.1
  exact (d.adjusted_window band.1 band.2).1

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.first_omissions
#print axioms Reservations.Assembly.Discount.Cutoff.covered_savings
