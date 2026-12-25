import Reservations.ProposalNextCommon
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Bounding any heavy subset by the split mass

Count all inactive rows once. The only other rows that can cost
anything beyond their kept amount have at least two positive shares
on the restricted set. They retain at least a reciprocal-cardinality
fraction of their restricted mass.
-/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 6800
variable {I V : Type*} (D : Cell I V) {S : Finset V}

def several (S : Finset V) (i : I) :=
  ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ D.hitsBoth v w i

theorem several_witness {i : I} (hi : D.several S i) :
    ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ D.hitsBoth v w i := hi

theorem col_peak {v : V} (hv : v ∈ D.rem) : D.b v ≤ D.peak := by
  have hu := single_le_sum (f:=fun t => D.b t - ∑ i ∈ D.live, D.share i t)
    (fun _ ht => sub_nonneg.mpr (D.col _ ht)) hv
  have hk := sum_le_sum (s:=D.live) fun i hi => D.keep i hi v hv
  unfold peak unused
  linarith only [hu,hk]

theorem subset_peak (hS : S ⊆ D.rem) :
    ∑ v ∈ S, D.b v ≤ (S.card:ℝ)*D.peak := by
  have h := sum_le_sum (s:=S) fun v hv => D.col_peak (hS hv)
  rwa [sum_const,nsmul_eq_mul] at h

theorem pair_peak {v u : V} (hne : v ≠ u) (hv : v ∈ D.rem) (hu : u ∈ D.rem) :
    D.b v + D.b u ≤ D.peak + D.hitMass (D.hitsBoth v u)/2 := by
  have ht : ({v,u} : Finset V) ⊆ D.rem := insert_subset hv (singleton_subset_iff.mpr hu)
  have h := D.away_poles hne hv hu
  rw [D.loss_peak,← sum_sdiff ht,sum_pair hne] at h
  linarith only [h,D.lesser_hit hne hv hu]

theorem row_subset (hS : S ⊆ D.rem) {i : I} (hi : i ∈ D.live) :
    ∑ v ∈ S, D.share i v ≤ D.mass i :=
  (sum_le_sum_of_subset_of_nonneg hS fun _ hv _ => D.nonneg i hi _ hv).trans (D.row i hi)

theorem row_singleton (hS : S ⊆ D.rem) {i : I} (hi : i ∈ D.live) (h : ¬D.several S i) :
    ∑ v ∈ S, D.share i v ≤ D.kept i := by
  by_cases some : ∃ v ∈ S, 0 < D.share i v
  · obtain ⟨v,hv,hp⟩ := some
    rw [sum_eq_single_of_mem v hv]
    · exact D.keep i hi v (hS hv)
    intro w hw hwv
    exact le_antisymm (le_of_not_gt fun hh => h ⟨w,hw,v,hv,hwv,hh,hp⟩)
      (D.nonneg i hi _ (hS hw))
  exact (sum_nonpos fun v hv => le_of_not_gt fun hh => some ⟨v,hv,hh⟩).trans (D.keep_nn i hi)

theorem subset_fraction (hS : S ⊆ D.rem) (hp : S.Nonempty) {i : I} (hi : i ∈ D.live) :
    ∑ v ∈ S, D.share i v ≤ D.kept i + (1-1/(S.card:ℝ))*D.mass i := by
  have hk : 1 ≤ (S.card:ℝ) := by exact_mod_cast hp.card_pos
  have h₁ := sum_le_sum (s:=S) fun v hv => D.keep i hi v (hS hv)
  rw [sum_const,nsmul_eq_mul] at h₁
  have h₀ : 0 < (S.card:ℝ) := zero_lt_one.trans_le hk
  have h₂ := mul_le_mul_of_nonneg_right (D.row_subset hS hi) (sub_nonneg.mpr hk)
  rw [sub_mul,div_mul_eq_mul_div,one_mul]
  rw [← add_sub_assoc,le_sub_iff_add_le]
  rw [← le_sub_iff_add_le',div_le_iff₀ h₀]
  linarith only [h₁,h₂]

theorem subset_mass (hS : S ⊆ D.rem) (hp : S.Nonempty) (p : I → Prop) :
    ∑ v ∈ S, D.b v ≤ D.peak + D.hitMass (fun i => ¬ p i) +
      (1-1/(S.card:ℝ))*D.hitMass (fun i => p i ∧ D.several S i) := by
  have hu : ∑ v ∈ S, (D.b v - ∑ i ∈ D.live, D.share i v) ≤ D.unused :=
    sum_le_sum_of_subset_of_nonneg hS fun v hv _ => sub_nonneg.mpr (D.col v hv)
  rw [sum_sub_distrib,sum_comm (s:=S) (t:=D.live)] at hu
  rw [peak,add_assoc,add_assoc]
  refine (sub_le_iff_le_add.mp hu).trans (add_le_add le_rfl ?_)
  rw [hitMass,hitMass,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases ht : p i
  · simp only [ht,not_true_eq_false,ite_false,true_and,zero_add]
    split
    · exact D.subset_fraction hS hp hi
    rw [mul_zero,add_zero]
    exact D.row_singleton hS hi (by assumption)
  simp only [ht,not_false_eq_true,ite_true,false_and,ite_false,mul_zero,add_zero]
  exact (D.row_subset hS hi).trans (le_add_of_nonneg_left (D.keep_nn i hi))

end Reservations.Laminar.HeadTripod.Cell
#print axioms Reservations.Laminar.HeadTripod.Cell.pair_peak
#print axioms Reservations.Laminar.HeadTripod.Cell.subset_mass
