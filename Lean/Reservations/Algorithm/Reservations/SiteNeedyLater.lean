import Reservations.SiteNeedyChoice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Recovering the unallocated mass of a later farthest contact (§12)

Deduct the selected mass minus θ from the one later target before
using the existing partition identity. No second copy of D′ is charged.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Grid
set_option maxHeartbeats 850000
set_option maxRecDepth 3800
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (Q : Schedule R R.children) {s : Step n} {U V : Piece n}

theorem part_cap (hx : x ∈ subtourLP n) {t : Step n} (ht : t ∈ Q.steps)
    {A : Piece n} (ha : A ∈ t.ends) (hs : s ∈ Q.steps) :
    Q.part t s A ≤ (Column.theta:ℝ) :=
  (single_le_sum (f := fun j => Q.part t j A)
    (fun j _ => (Q.part_valid hx ht ha j).1) hs).trans (Q.at_most_theta hx ht ha)

theorem later_unallocated (hx : x ∈ subtourLP n) (hs : s ∈ Q.steps)
    (hp : s.increase R = 0) (hu : U ∈ s.ends) (hv : V ∈ s.C) (hn : V ∉ Q.final) :
    R.link U V - (Column.theta:ℝ) + mateDifference x s ≤ Q.deficit s - Q.allocated s := by
  let δ := R.link U V - (Column.theta:ℝ)
  let f := fun A => R.load s A - if A = V then δ else 0
  have hpart {t : Step n} (ht : t ∈ Q.steps) {A : Piece n} (ha : A ∈ t.ends) :
      Q.part t s A ≤ if t.live ⊆ s.rest then f A else 0 := by
    have hab := (Q.part_valid hx ht ha s).2
    by_cases h : A = V
    · subst A
      unfold f
      split
      next hh =>
        rw [ite_eq_left rfl]
        dsimp only [δ]
        linarith only [Q.part_cap hx ht ha hs,link_to_end (R := R) hx V hu]
      next hh => rwa [ite_eq_right hh] at hab
    simpa only [f,ite_eq_right h,sub_zero] using hab
  have hf : Q.finalMass s + Q.allocated s ≤ ∑ A ∈ s.rest, f A := by
    rw [Q.rest_partition hs]
    apply add_le_add
    · exact le_of_eq (sum_congr rfl fun A hA => by
        unfold f
        rw [ite_eq_right (fun he : A = V => hn (he ▸ hA)),sub_zero])
    unfold allocated
    refine sum_le_sum fun t ht => ?_
    refine (add_le_add (hpart ht (mem_insert_self ..))
      (hpart ht (mem_insert_of_mem (mem_singleton_self _)))).trans_eq ?_
    split <;> simp
  have hr := (Q.selected s hs).toAvailable.C_sub
  dsimp only [f] at hf
  rw [sum_sub_distrib,sum_ite_eq' _ V,ite_eq_left (hr hv),← sum_sdiff hr] at hf
  have hw := Q.weak_mass hx hs ((Q.sideCredit_primary hx hs hp).trans_lt zero_lt_one)
  rw [Q.sideCredit_primary hx hs hp] at hw
  rw [deficit,ite_eq_left hp,mul_zero]
  dsimp only [δ] at hf
  linarith only [hf,hw,Q.principal_capacities hx hs]
end Reservations.Bands.Region.Schedule
