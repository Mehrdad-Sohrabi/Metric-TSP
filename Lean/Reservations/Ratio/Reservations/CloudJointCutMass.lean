import Reservations.PrincipalBonus
import Reservations.PairAllocation

/-! A primary pair has a lower bound at each end. Retaining the excess
of that end is essential when the entire end is added to a subtour cut. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules
set_option maxHeartbeats 950000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {i : Fin L.m} {U : Piece n}

theorem member_mass (hp : L.Principal i) (hu : U ∈ (L.step i).ends) :
    0.332 - 2 * (L.localPlan (L.site i)).deficit (L.step i) ≤
      2 * (∑ V ∈ (L.localPlan (L.site i)).final, (L.site i).link U V) - cutSum x U := by
  let Q := L.localPlan (L.site i)
  let s := L.step i
  let R := L.site i
  have bound (A) (ha : A ∈ s.ends) :
      (∑ B ∈ Q.final, R.link A B) ≤ cutSum x A - pairSum x s.U s.V - (s.trial x).b :=
    (sum_le_sum_of_subset_of_nonneg (Q.after _ (L.in_plan i))
      (fun _ _ _ => R.link_nn hx _ _)).trans
      ((Q.selected _ (L.in_plan i)).primary_bound hx hp ha)
  have eq := ((Q.selected _ (L.in_plan i)).site_terms hx).2.2
  have z : (s.trial x).z = 1 - pairSum x s.U s.V - (s.trial x).b := rfl
  have hz : 0.166 ≤ (s.trial x).z :=
    (show (0.166:ℝ) ≤ Column.f by norm_num [Column.f]).trans ((Incidence.paperPolicy.threshold_min _).trans (L.selected i).eligible.2.2)
  have defeq : Q.deficit s = (s.trial x).H -
      ((∑ V ∈ Q.final, R.link s.U V) + ∑ V ∈ Q.final, R.link s.V V) := by
    have p : s.increase R = 0 := hp
    rw [Bands.Region.Schedule.deficit,ite_eq_left p,mul_zero,add_zero,
        Bands.Region.Schedule.finalMass]
    simp only [R,Bands.Region.load,sum_add_distrib]
  change 0.332 - 2 * Q.deficit s ≤ 2 * (∑ V ∈ Q.final, R.link U V) - cutSum x U
  have h := (Q.selected _ (L.in_plan i)).toAvailable
  change U ∈ insert s.U {s.V} at hu
  rcases mem_insert.mp hu with rfl|hv
  · linarith only [eq,z,hz,defeq,bound s.V (mem_insert_of_mem (mem_singleton_self _)),
      R.child_excess hx (h.sub h.left)]
  rw [mem_singleton.mp hv]
  linarith only [eq,z,hz,defeq,bound s.U (mem_insert_self ..),
    R.child_excess hx (h.sub h.right)]

theorem member_proper (hu : U ∈ (L.step i).ends) :
    U ⊆ L.U i ∪ L.V i ∧ ¬ L.U i ∪ L.V i ⊆ U := by
  have d : Disjoint (L.U i) (L.V i) := Bands.Region.Step.disjoint_uv (L.avail i)
  change U ∈ insert (L.U i) {L.V i} at hu
  rcases mem_insert.mp hu with rfl|hv
  · obtain ⟨a,ha⟩ := (L.V_cell i).nonempty
    exact ⟨subset_union_left,fun h => disjoint_left.mp d (h (mem_union_right _ ha)) ha⟩
  rw [mem_singleton.mp hv]
  obtain ⟨a,ha⟩ := (L.U_cell i).nonempty
  exact ⟨subset_union_right,fun h => disjoint_left.mp d ha (h (mem_union_left _ ha))⟩

end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.member_mass
