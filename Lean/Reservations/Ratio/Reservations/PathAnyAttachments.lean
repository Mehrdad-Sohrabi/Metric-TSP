import Reservations.PathMiddleExtension
import Reservations.ChildPathLedger

/-!
# Section 6.4, an arbitrary choice of attachment edges

For every family of child trees extending the regional block forests,
all surviving block edges retain their full mass. Charging one for each
remaining edge suffices. The argument uses no restriction on which
attachments are selected and allows any middle set.
-/
noncomputable section
namespace Reservations.Grid
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Column Bands Paths.Graphic
open scoped Classical
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
  {L : D.Schedules hx} {K : Labels n}

def childCap (L : D.Schedules hx) (R : D.Region) (e : Label R.children.card) :=
  min 1 (∑ f ∈ (@ite _ (Disjoint ({R.kid e.out.1, R.kid e.out.2} : Finset (Piece n)) L.removals)
    (Classical.propDecidable _) (betweenEdges (R.kid e.out.1) (R.kid e.out.2)) ∅), x f)

theorem childCap_nn (L : D.Schedules hx) (R : D.Region) (e : Label R.children.card) :
    0 ≤ childCap L R e := le_min zero_le_one (sum_nonneg fun _ _ => hx.1 _)

theorem ChildTrees.cap_at (C : ChildTrees D) (L : D.Schedules hx) (R : D.Region)
    (e : ↥(C.tree R)) :
    min 1 (∑ f ∈ (C.adj R e).bundle L, x f) = childCap L R e.val := by
  rfl

theorem ChildTrees.childCap_cost (C : ChildTrees D) (L : D.Schedules hx) (R : D.Region) :
    (∑ e : ↥(C.tree R), (1 - min 1 (∑ f ∈ (C.adj R e).bundle L, x f))) =
      ((C.tree R).card:ℝ) - ∑ e ∈ C.tree R, childCap L R e := by
  simp_rw [C.cap_at L R]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_coe,sum_coe_sort]

namespace Blocks
variable (B : Blocks L)

theorem cap_lift (R : D.Region) :
    (∑ e ∈ (B R).lift, childCap L R e) = ∑ e ∈ B.trees.tree R, childCap L R e := by
  refine sum_subset (B.lift_sub R) fun e he hn => ?_
  rw [← B.trees.cap_at L R ⟨e,he⟩]
  rw [B.added_bundle R ⟨e,he⟩ hn,sum_empty,min_eq_right zero_le_one]

theorem cap_any (C : ChildTrees D) (R : D.Region) (sub : (B R).lift ⊆ C.tree R) :
    (∑ e : ↥(C.tree R), (1 - min 1 (∑ f ∈ (C.adj R e).bundle L, x f))) ≤
      (L.localPlan R).attachmentCount + ∑ e ∈ (B R).all, (1 - (L.localPlan R).cap e) := by
  have he := Nat.add_right_cancel ((R.tree_card (C.forest R)).trans
    (R.tree_card (B.trees.forest R)).symm)
  rw [← B.region_sum,C.childCap_cost,B.trees.childCap_cost,he,← B.cap_lift]
  exact sub_le_sub_left (sum_le_sum_of_subset_of_nonneg sub (fun e _ _ => childCap_nn L R e)) _

theorem any_path (C : ChildTrees D) (sub : ∀ R, (B R).lift ⊆ C.tree R)
    (hc : IsMetric c) (ht : IsKruskal (-c) K) (M : Finset (Fin (C.fullPrescription K).count)) :
    (((C.fullPrescription K).withMid M).links L hc ht).path ≤
      ∑ R : D.Region, R.price * ((L.localPlan R).attachmentCount +
        ∑ e ∈ (B R).all, (1 - (L.localPlan R).cap e)) := by
  rw [Prescription.withMid_path,ChildTrees.fullPrescription,Prescription.withFree_path,C.path_eq]
  exact sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (B.cap_any C R (sub R)) (D.positive R.level).le

end Blocks
end Reservations.Grid
