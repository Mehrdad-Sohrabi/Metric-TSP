import Reservations.SiteTodayPaid
/-!
# Remaining cost after the directly reached blocks are pruned (§11)

The full debit of each represented site has been paid. Additional
removed links and unused portions of the site toll are credited at
actual amounts. The only term left on the right is one high-price
unit per remaining spoke beyond the first at its site.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2800000
set_option maxRecDepth 9800
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (Y : ℤ → Piece n → Labels n) (W : Realized L T)
local notation "ℱ" => family J A hh hc hT
local notation "ℬ" => networks J A hh hc hT

def remainder :=
  ∑ j : ↥(ℱ).levels, Windows.floorPrice d j.val * ((ℬ).removed j * (1+h))

def extraOmissions (T : Labels n) :=
  (∑ e ∈ omittedLinks J A h T, Windows.clipped d e) -
    ∑ i ∈ used J A hh, unitAt L i

def unusedToll :=
  (∑ j : ↥(ℱ).levels, Windows.floorPrice d j.val * ((ℬ).rows j).charges) -
    ∑ i ∈ used J A hh, forfeited W i

def due := remainder J A hh hc hT - extraOmissions J A hh T - unusedToll J A hh hc hT W

theorem unit_identity :
    (∑ j : ↥(ℱ).levels, Windows.floorPrice d j.val * (ℬ).represented j) =
      ∑ i ∈ used J A hh, unitAt L i := by
  rw [group_units]
  exact sum_coe_sort J (fun j => Windows.floorPrice d j * (A j).represented hh)

theorem balance :
    (ℬ).reductions + (∑ i ∈ used J A hh, forfeited W i) -
      (∑ e ∈ omittedLinks J A h T, Windows.clipped d e) = due J A hh hc hT W := by
  rw [due,extraOmissions,unusedToll,←unit_identity J A hh hc hT]
  unfold ContactFamily.Networks.reductions remainder
  have height : ∀ j, (ℱ).h j = h := fun _ => rfl
  simp only [height,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  ring

theorem fee_paid (v : Valid (ℱ) Y) : exactFee J A hh hc hT Y W v ≤ due J A hh hc hT W := by
  rw [←balance]
  exact le_sub_iff_add_le.mpr (direct_price J A hh hc hT Y W v)

theorem due_le : due J A hh hc hT W ≤ remainder J A hh hc hT := by
  have a : 0 ≤ extraOmissions J A hh T := sub_nonneg.mpr (first_omissions J A hh hc hT W)
  have b : 0 ≤ unusedToll J A hh hc hT W := sub_nonneg.mpr (covered_savings J A hh hc hT W)
  exact (sub_le_self _ b).trans (sub_le_self _ a)

theorem covered_of_count (v : Valid (ℱ) Y)
    (count : ∀ j ∈ J, ((A j).data hh).forest.card = (A j).represented hh) :
    exactFee J A hh hc hT Y W v ≤ 0 := by
  apply (fee_paid J A hh hc hT Y W v).trans
  apply (due_le J A hh hc hT W).trans
  refine le_of_eq (sum_eq_zero ?_)
  intro j _
  have zero : (ℬ).removed j = 0 := Nat.sub_eq_zero_of_le (count j j.property).le
  rw [zero,Nat.cast_zero,zero_mul,mul_zero]

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.fee_paid
#print axioms Reservations.Assembly.Discount.Cutoff.due_le
