import Reservations.PathChild
import Reservations.HeadJointChild
import Reservations.AttachmentBill
import Reservations.SpokePiece

/-! §11 (S6). Each contacted final child belongs to only one region.
Count it once at its arrival price regardless of its spoke multiplicity. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Vertices
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes
set_option maxHeartbeats 1500000
set_option maxRecDepth 7300
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : d.Schedules hx) (hc : IsMetric c)
  (J : Finset ℤ) (V : ℤ → Finset (Piece (n+1)))

def atLevel (d : Bands c x) (j : ℤ) := univ.filter fun R : d.Region => R.level = j

def portion (x : Vec (n+1)) (U : Piece (n+1)) := Child.spoke (Grid.excess x U)

theorem nonneg (U : Piece (n+1)) : 0 ≤ portion x U := by
  unfold portion Child.spoke
  split
  · exact mul_nonneg (by norm_num) (le_max_left _ _)
  exact le_rfl

def assigned (j : ℤ) (U : Piece (n+1)) : Prop :=
  ∃ R : d.Region, R.level = j ∧ U ∈ (L.localPlan R).final ∧ cutSum x U - 2 ≤ (Column.y:ℝ)

theorem cover (j : ℤ) (valid : ∀ U ∈ V j, assigned L j U) :
    0.118 * d.s j * (∑ U ∈ V j, max (PieceBudget.excess x U - 0.045) 0) ≤
      ∑ R ∈ atLevel d j, R.price * ∑ U ∈ (L.localPlan R).final, portion x U := by
  have eq {U : Piece (n+1)} (mem : U ∈ V j) :
      0.118 * max (PieceBudget.excess x U - 0.045) 0 = portion x U := by
    obtain ⟨R,_,m,le⟩ := valid U mem
    rw [portion,Child.spoke,HeadPole.child_excess_eq R ((L.localPlan R).final_sub m),
      ite_eq_left le,max_comm]
    rfl
  have includeV : V j ⊆ (atLevel d j).biUnion (fun R => (L.localPlan R).final) := by
    intro U hu
    obtain ⟨R,level,mem,_⟩ := valid U hu
    exact mem_biUnion.mpr ⟨R,mem_filter.mpr ⟨mem_univ _,level⟩,mem⟩
  have apart : ∀ R ∈ atLevel d j, ∀ S ∈ atLevel d j, R ≠ S →
      Disjoint (L.localPlan R).final (L.localPlan S).final := by
    intro R _ S _ ne
    exact disjoint_left.mpr fun U a b => ne (Grid.child_unique
      ((L.localPlan R).final_sub a) ((L.localPlan S).final_sub b))
  have bound := sum_le_sum_of_subset_of_nonneg (f:=portion x) includeV
    (fun U _ _ => nonneg U)
  rw [sum_biUnion apart] at bound
  rw [mul_comm (0.118:ℝ),mul_assoc,mul_sum,sum_congr rfl (fun U hu => eq hu)]
  refine (mul_le_mul_of_nonneg_left bound (d.positive _).le).trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun R hR => ?_
  rw [Bands.Region.price,(mem_filter.mp hR).2]

theorem spend (valid : ∀ j ∈ J, ∀ U ∈ V j, assigned L j U) :
    (∑ j ∈ J, 0.118 * d.s j * (∑ U ∈ V j, max (PieceBudget.excess x U - 0.045) 0)) ≤
      Reservations.Directed.childRoom hc L := by
  have apart : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → Disjoint (atLevel d j) (atLevel d k) := by
    intro j _ k _ ne
    exact disjoint_left.mpr fun R a b => ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have all := sum_le_sum (s:=J) fun j hj => cover L V j (valid j hj)
  rw [←sum_biUnion apart] at all
  rw [Reservations.Directed.childRoom,L.final_bill hc]
  exact all.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun R _ _ => mul_nonneg (d.positive R.level).le (sum_nonneg fun U _ => nonneg U)))

end Reservations.Assembly.Discount.Cutoff.Vertices
#print axioms Reservations.Assembly.Discount.Cutoff.Vertices.spend
