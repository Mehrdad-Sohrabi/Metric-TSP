import Reservations.TreePrescription

/-!
# Exact deficit of the assembled covering tree

For an attachment there is no common mass. On a surviving edge we
use the full mass capped at one, before the high-price restriction.
This is the path term of the very same ledger used by the cover.
-/
noncomputable section
namespace Reservations.Grid
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {R : d.Region} {e : Label R.children.card}

def survivingMass (L : d.Schedules hx) (R : d.Region) (e : Label R.children.card) :=
  if ∀ i ∈ e, R.childAt i ∈ (L.localPlan R).final then min 1 (Incidence.mass x R.childAt e)
  else 0

theorem Adjacency.onEdge_cap (L : d.Schedules hx) (he : e ∈ R.fullEdges) :
    min 1 (∑ a ∈ (onEdge R e he).bundle L, x a) = survivingMass L R e := by
  rw [bundle,survivingMass]
  by_cases h : (onEdge R e he).accept L
  · rw [ite_eq_left h,ite_eq_left ((onEdge_accept L he).mp h),onEdge_mass]
  rw [ite_eq_right h,ite_eq_right (mt (onEdge_accept L he).mpr h),sum_empty,min_eq_right zero_le_one]

theorem surviving_reinsert (L : d.Schedules hx) (R : d.Region)
    (e : Label (L.localPlan R).final.card) :
    survivingMass L R (Sym2.map (L.localPlan R).reinsert e) = (L.localPlan R).cap e := by
  let q := L.localPlan R
  have h : ∀ i ∈ Sym2.map q.reinsert e, R.childAt i ∈ q.final := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := Sym2.mem_map.mp hi
    rw [q.reinsert_eq]
    exact q.U_mem _
  rw [survivingMass,ite_eq_left h]
  induction e using Sym2.ind with
  | _ i j =>
    change min 1 (pairSum x (R.childAt (q.reinsert i)) (R.childAt (q.reinsert j))) = _
    rw [q.reinsert_eq,q.reinsert_eq]
    rfl

theorem surviving_added {B : (L.localPlan R).BlockTrees}
    (E : Bands.Region.Schedule.Completion B) (he : e ∈ E.added) :
    survivingMass L R e = 0 := by
  apply ite_eq_right
  intro h
  induction e using Sym2.ind with
  | _ i j =>
    rcases E.added_incident he with hn|hn
    · exact hn (h i (Sym2.mem_mk_left _ _))
    exact hn (h j (Sym2.mem_mk_right _ _))

namespace TreeFamily
variable (A : TreeFamily L) (Z : Labels n) (hZ : ∀ e ∈ Z, c e = 0)
  {K : Labels n} (hc : IsMetric c) (hK : IsKruskal (-c) K)

def localLoss (R : d.Region) := (L.localPlan R).attachmentCount +
  ∑ e ∈ (A.block R).all, (1-(L.localPlan R).cap e)

theorem regional_loss (R : d.Region) :
    (∑ e ∈ (A.chosen R).edges, (1-survivingMass L R e)) = A.localLoss R := by
  let E := A.chosen R
  rw [E.sum_split]
  have ha : (∑ e ∈ E.added, (1-survivingMass L R e)) = (L.localPlan R).attachmentCount := by
    rw [← E.added_count]
    calc
      _ = ∑ _ ∈ E.added, (1:ℝ) := by
        refine sum_congr rfl fun e he => ?_
        rw [surviving_added E he,sub_zero]
      _ = _ := by simp
  rw [ha,localLoss]
  exact congrArg (_ + ·) (sum_congr rfl fun e _ => congrArg (1 - ·) (surviving_reinsert L R e))

theorem path :
    ((A.prescribe Z hZ).links L hc hK).path =
      ∑ R : d.Region, R.price * A.localLoss R := by
  let f := fun a : Link d => a.price*(1-min 1 (∑ e ∈ a.bundle L, x e))
  change (∑ i, f ((A.prescribe Z hZ).link i)) = _
  rw [A.sum_links Z hZ f, sum_eq_zero (s := (univ : Finset ↥Z)) (by
    intro e _
    change (0:ℝ) * _ = 0
    rw [zero_mul]),add_zero]
  refine sum_congr rfl fun R _ => ?_
  rw [← A.regional_loss R,mul_sum,← sum_attach (A.chosen R).edges]
  refine sum_congr rfl fun e _ => ?_
  change R.price * (1-min 1 (∑ t ∈ (Adjacency.onEdge R e.val
    ((A.chosen R).full.sub e.property)).bundle L, x t)) = _
  rw [Adjacency.onEdge_cap]

/-- Separate the optimization of the individual blocks from all
attachment choices, preserving the exact cost of each full-mass deficit. -/
theorem path_blocks :
    ((A.prescribe Z hZ).links L hc hK).path =
      ∑ R : d.Region, R.price * ((L.localPlan R).attachmentCount +
        ∑ J ∈ (L.localPlan R).blocks.blocks, ∑ e ∈ (A.block R).tree J,
          (1-(L.localPlan R).cap e)) := by
  rw [A.path Z hZ hc hK]
  refine sum_congr rfl fun R _ => ?_
  rw [localLoss,Bands.Region.Schedule.BlockTrees.all,sum_biUnion (A.block R).disjoint]

end TreeFamily
end Reservations.Grid
