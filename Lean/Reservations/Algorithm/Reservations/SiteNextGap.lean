import Reservations.SiteNextSpokePay
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The remaining spoke correction after every direct component payment

The count is forest edges less the number of distinct components
touched at represented sites, with multiplicity across sites. The
price is the upper endpoint of the selected window at that level.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
open Bands.Region.Step Bands.Residual
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ}
  {D E : Finset (Piece n)} {e : Label n} {i : Fin L.m} {V : Piece n}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (W : Realized L T)
local notation "ℱ" => family J A hh hc hT
local notation "ℬ" => networks J A hh hc hT

theorem use_tolls :
    (∑ i ∈ used J A hh, unitAt L i * Rows.toll L h i) ≤
      ∑ j : ↥(ℱ).levels, Windows.floorPrice d j.val * ((ℬ).rows j).charges := by
  rw [group_used]
  change _ ≤ ∑ j : ↥J, Windows.floorPrice d j.val * ((bundle J A hh hc hT j).row.charges)
  rw [← sum_coe_sort J (fun j => ∑ i ∈ usedAt (A j) hh, unitAt L i * Rows.toll L h i)]
  refine sum_le_sum fun j _ => ?_
  have sub : usedAt (A j) hh ⊆ (A j).P.sites := by
    intro i hi
    obtain ⟨e,he,_,rfl⟩ := (used_iff A hh).mp hi
    exact ((A j).P.mem_contacts.mp he).1
  rw [Rows.charges,(bundle J A hh hc hT j).sites,mul_sum]
  refine le_trans (b:=∑ i ∈ usedAt (A j) hh, Windows.floorPrice d j * Rows.toll L h i)
    (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sub ?_)
  · intro i hi
    rw [unitAt,used_level A hh hi]
  exact fun i _ _ => mul_nonneg (Windows.floor_pos d _).le (toll_nonneg hh i)

theorem return_paid :
    (∑ i ∈ used J A hh, returnCredit (h:=h) J A i) ≤
      extraOmissions J A hh T + unusedToll J A hh hc hT W := by
  have K := sum_le_sum (s:=used J A hh) (fun i _ => pay_blocks J A hh hc hT W i)
  simp only [sum_add_distrib] at K
  rw [extraOmissions,unusedToll]
  linarith only [K,use_tolls J A hh hc hT,
    total_drops (h:=h) J A hc T (used J A hh)]

def hitCount (j : ℤ) := ∑ i ∈ usedAt (A j) hh, (reachedBlocks (h:=h) J A i).card

def shortCount (j : ℤ) := ((A j).data hh).forest.card - hitCount J A hh j
def shortfall := ∑ j ∈ J, Bands.Schedules.ceiling d j h * shortCount J A hh j

omit [NeZero n] in
theorem returns :
    (∑ i ∈ used J A hh, returnCredit (h:=h) J A i) =
      ∑ j ∈ J, Windows.floorPrice d j * (((hitCount J A hh j : ℝ) -
        (A j).represented hh) * (1+h)) := by
  rw [group_used]
  refine sum_congr rfl fun j _ => ?_
  have e : (∑ i ∈ usedAt (A j) hh, returnCredit (h:=h) J A i) =
      ∑ i ∈ usedAt (A j) hh, Windows.floorPrice d j *
        (((reachedBlocks (h:=h) J A i).card : ℝ)-1)*(1+h) :=
    sum_congr rfl fun i hi => by rw [returnCredit,unitAt,used_level A hh hi]
  rw [e,←sum_mul,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,mul_assoc]
  simp only [hitCount,Nat.cast_sum]
  rfl

theorem short_paid : due J A hh hc hT W ≤ shortfall J A hh := by
  have first : due J A hh hc hT W ≤ remainder J A hh hc hT -
      ∑ i ∈ used J A hh, returnCredit (h:=h) J A i := by
    rw [due]
    linarith only [return_paid J A hh hc hT W]
  apply first.trans
  rw [returns,remainder,shortfall]
  change (∑ j : ↥J, Windows.floorPrice d j.val *
    (((((A j).data hh).forest.card - (A j).represented hh : ℕ) : ℝ) * (1+h))) - _ ≤ _
  rw [sum_coe_sort J (fun j => Windows.floorPrice d j *
    (((((A j).data hh).forest.card - (A j).represented hh : ℕ) : ℝ) * (1+h))),← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have p : (A j).represented hh ≤ ((A j).data hh).forest.card := card_image_le
  have q : (((A j).data hh).forest.card:ℝ) - hitCount J A hh j ≤ shortCount J A hh j := by
    rw [shortCount]
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show ((A j).data hh).forest.card ≤
      ((A j).data hh).forest.card - hitCount J A hh j + hitCount J A hh j by omega)
  rw [Nat.cast_sub p,Bands.Schedules.ceiling]
  have z := mul_le_mul_of_nonneg_left q
    (mul_nonneg (Windows.floor_pos d j).le (add_nonneg zero_le_one hh.1.le))
  linarith only [z]

theorem short_zero
    (count : ∀ j ∈ J, ((A j).data hh).forest.card ≤ hitCount J A hh j) :
    due J A hh hc hT W ≤ 0 := by
  refine (short_paid J A hh hc hT W).trans (le_of_eq (sum_eq_zero ?_))
  intro j hj
  rw [shortCount,Nat.sub_eq_zero_of_le (count j hj),Nat.cast_zero,mul_zero]

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.short_paid
#print axioms Reservations.Assembly.Discount.Cutoff.short_zero
