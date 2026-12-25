import CloudCoverJoinChoice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The actual graph positions printed by the program satisfy
the signed comparison. A free row gets its coefficient's sign.
The ambient linear functional is used only for the correctness proof. -/
noncomputable section
namespace Reservations.Paper.SignedJoin.Layout
open Finset TSPGap DirectedLP Reservations.Parity
open scoped Classical symmDiff
set_option maxHeartbeats 1550000
set_option maxRecDepth 8100
variable {V E I W : Type} [Fintype V] [Fintype E] [Fintype I]
  [AddCommGroup W] [Module F W] {G : MGraph V E} {n k : ℕ}
  {B : Layout G n k} {A : List Item} {d : I → ℚ} {edge : E ↪ I} {r : I → W}

theorem select_linear {solve : JoinSolver} (hs : Solves solve)
    (h : Lists A (B.item (fun e => d (edge e))))
    (hg : Cographic G edge r) {b : I → ℝ} (hb : CutConstraints r b) :
    let X := B.picked (select solve (n,A))
    ∃ y : W →ₗ[F] F,
      (∀ e, y (r (edge e)) = 1 ↔ e ∈ X) ∧
      (∀ i, (∀ e, edge e ≠ i) → (y (r i) = 1 ↔ 0 < d i)) ∧
      (∑ i, (d i:ℝ)*b i) ≤ ∑ i, if y (r i) = 1 then (d i:ℝ) else 0 := by
  let w := fun i => (d i:ℝ)
  obtain ⟨H,best,out⟩ := solve_spec hs h
  let J := B.pull H false
  have pos : favorable (fun e => d (edge e)) = positiveEdges edge w := by
    ext i
    simp [favorable,positiveEdges,w]
  have low : Cheapest G (fun i => |w (edge i)|) (positiveEdges edge w) J := by
    rw [← pos]
    exact (prices h).cheapest best
  obtain ⟨K,hk,hcost⟩ := G.exists_join_cost_le (fun e => |w (edge e)|)
    (fun _ => abs_nonneg _) (T := G.odd (positiveEdges edge w))
    ⟨positiveEdges edge w,rfl⟩ (y := fun e => flipped w b (edge e))
    (fun _ => flipped_nonneg hb w _) (flipped_feasible hg hb w)
  have bound : (∑ e ∈ J, |w (edge e)|) ≤ ∑ i, flipped w b i * |w i| := by
    refine (low.optimal _ hk).trans (hcost.trans ?_)
    have hle := sum_le_sum_of_subset_of_nonneg
      (f := fun i => flipped w b i * |w i|) (subset_univ (univ.map edge))
      (fun i _ _ => mul_nonneg (flipped_nonneg hb w i) (abs_nonneg _))
    rw [sum_map] at hle
    exact hle
  obtain ⟨y,hy⟩ := corrected_lift hg w J low.join
  have bit (i : I) : y (r i) = 1 ↔ i ∈ corrected edge w J := by
    rw [hy]
    simp [assignment]
  dsimp only
  refine ⟨y,?_,?_,?_⟩
  · intro e
    rw [bit,read_selected h out,pos]
    change edge e ∈ corrected edge w J ↔ e ∈ positiveEdges edge w ∆ J
    simp [corrected,positiveEdges,positives,Finset.mem_symmDiff]
  · intro i hi
    have ne : i ∉ J.map edge := by
      intro he
      obtain ⟨e,_,eq⟩ := mem_map.mp he
      exact hi _ eq
    simp [bit,corrected,positives,Finset.mem_symmDiff,ne,w]
  change (∑ i, w i*b i) ≤ ∑ i, if y (r i) = 1 then w i else 0
  simp_rw [bit]
  rw [corrected_score,← signed_identity w b]
  exact sub_le_sub_left bound _

end Reservations.Paper.SignedJoin.Layout
#print axioms Reservations.Paper.SignedJoin.Layout.select_linear
