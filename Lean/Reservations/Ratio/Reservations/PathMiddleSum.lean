import Reservations.PathMiddleHeld

/-!
# Lemma 6.3, summing the retained premiums over the actual child trees

The full α-weighted predecessor margin on every ordinary--ordinary
prescription is paid from (v b / t) Z_mid. This includes any subset
used as triangle middles and does not rely on assigning distinct
indices to individual path diagrams.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic Paths.Search Paths.Polygon.Problem
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {K : Labels n}
  {S : ∀ R, (L.localPlan R).PriceSeed} (P : PriceFamily L S) {C : ChildTrees d}
  (hc : IsMetric c) (ht : IsKruskal (-c) K)
  (sub : ∀ R, (P.bases.optimized R).lift ⊆ C.tree R)

def middleTotal := ∑ R, R.price*∑ J ∈ (L.localPlan R).blocks.blocks,
  ∑ e ∈ (P.bases R).locked J, P.previousMargin R e

theorem middle_total :
    P.middleTotal ≤ (P.markedLinks hc ht sub).ledger.midLoss := by
  let a := P.markedLinks hc ht sub
  let f := fun σ : P.bases.Middle => σ.1.price * P.previousMargin σ.1 σ.2.val
  have h : (∑ σ, f σ) ≤ ∑ σ, portionMargin a (P.bases.middleIndex K sub σ) :=
    sum_le_sum fun σ _ => P.margin_paid hc ht sub σ.1 σ.2
  have e₁ : (∑ σ, f σ) = P.middleTotal := by
    rw [Fintype.sum_sigma,middleTotal]
    refine sum_congr rfl fun R _ => ?_
    dsimp only [f]
    rw [← mul_sum,sum_coe_sort,Blocks.middleEdges,sum_biUnion (P.bases.middle_disjoint R)]
  rw [e₁] at h
  change P.middleTotal ≤ ∑ i ∈ P.bases.middleSet K sub, portionMargin a i
  exact h.trans_eq (Finset.sum_map univ (P.bases.middleIndex K sub) (fun i => portionMargin a i)).symm

theorem middle_paid :
    α*P.middleTotal ≤ (Column.v:ℝ)*Paths.Global.middle (P.markedLinks hc ht sub) := by
  have hα : 0 ≤ α := (Rat.cast_nonneg (K := ℝ)).mpr Paths.Price.triangle.1
  have he : α ≤ (Column.v:ℝ)*Column.b/Column.t := by
    have hh := (Rat.cast_le (K := ℝ)).mpr Paths.Price.triangle.2.1
    push_cast at hh
    exact hh
  let a := P.markedLinks hc ht sub
  have hn : 0 ≤ a.ledger.midLoss :=
    sum_nonneg (s := a.mid) (f := portionMargin a) (fun _ _ => portionMargin_nn a _)
  refine (mul_le_mul_of_nonneg_left (P.middle_total hc ht sub) hα).trans
    ((mul_le_mul_of_nonneg_right he hn).trans_eq ?_)
  unfold Paths.Global.middle
  dsimp only [a]
  ring

end Reservations.Grid.PriceFamily
#print axioms Reservations.Grid.PriceFamily.middle_paid
