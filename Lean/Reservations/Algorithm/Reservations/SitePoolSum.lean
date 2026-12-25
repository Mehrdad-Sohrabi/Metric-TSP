import Reservations.SiteWitnessTree
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Counting the three possible requests of a site -/
noncomputable section
namespace Reservations.Assembly.SiteRequests
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} (Z : SiteRequests L) {C : ChildTrees D}

def total (i : Fin L.m) := ∑ j : Z.At i, Z.mass ⟨i,j⟩
def given (i : Fin L.m) (tag : Option (Piece (n+1))) : ℝ :=
  if h : Z.requested i tag then Z.mass ⟨i,⟨tag,h⟩⟩ else 0

theorem single_sum (i : Fin L.m) (tag : Option (Piece (n+1))) :
    (∑ j : Z.At i, if j.val = tag then Z.mass ⟨i,j⟩ else 0) = Z.given i tag := by
  rw [given]
  split
  next h =>
    let k : Z.At i := ⟨tag,h⟩
    rw [sum_eq_single k]
    · exact ite_eq_left rfl
    · intro j _ hj
      exact ite_eq_right (fun h => hj (Subtype.ext h))
    · exact fun he => (he (mem_univ _)).elim
  next h => exact sum_eq_zero fun j _ => ite_eq_right fun he : j.val = tag => h (he ▸ j.property)

theorem given_pool (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    Z.given i (some U) = max 0 (Z.pool i U) := by
  rw [given]
  split
  next h => exact (max_eq_right (show 0 ≤ Z.pool i U from h.2.le)).symm
  next h => exact (max_eq_left (not_lt.mp (fun h' => h ⟨hu,h'⟩))).symm

theorem given_extra (i : Fin L.m) : Z.given i none = max 0 (Z.witness i) := by
  rw [given]
  split
  next h => exact (max_eq_right (show 0 ≤ Z.witness i from le_of_lt h)).symm
  next h => exact (max_eq_left (not_lt.mp h)).symm

theorem total_eq (i : Fin L.m) :
    Z.total i = max 0 (Z.pool i (L.U i)) + max 0 (Z.pool i (L.V i)) + max 0 (Z.witness i) := by
  have hu : L.U i ∈ (L.step i).ends := mem_insert_self ..
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  rw [← given_pool Z i hu,← given_pool Z i hv,← given_extra,← single_sum,← single_sum,
    ← single_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hn : L.U i ≠ L.V i := (L.avail i).adj.ne
  rcases j with ⟨k,h⟩
  cases k with
  | none => simp
  | some u =>
    have hh : u = L.U i ∨ u = L.V i := (mem_insert.mp h.1).imp_right mem_singleton.mp
    rcases hh with rfl|rfl
    · simp [hn]
    · simp [Ne.symm hn]

theorem total_nonneg (i : Fin L.m) : 0 ≤ Z.total i := sum_nonneg fun _ _ => (Z.mass_pos _).le

theorem total_bound (i : Fin L.m) :
    Z.pool i (L.U i) + Z.pool i (L.V i) + Z.witness i ≤ Z.total i := by
  rw [total_eq]
  exact add_le_add (add_le_add (le_max_right ..) (le_max_right ..)) (le_max_right ..)

theorem pool_bound (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    Z.pool i U + Z.witness i ≤ Z.total i := by
  rw [total_eq]
  refine add_le_add ?_ (le_max_right ..)
  have hh : U = L.U i ∨ U = L.V i := (mem_insert.mp hu).imp_right mem_singleton.mp
  rcases hh with rfl|rfl
  · exact le_add_of_le_of_nonneg (le_max_right ..) (le_max_left ..)
  exact le_add_of_nonneg_of_le (le_max_left ..) (le_max_right ..)

end Reservations.Assembly.SiteRequests
