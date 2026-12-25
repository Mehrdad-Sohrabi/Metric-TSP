import Reservations.PathAdvanceTurnPoles
import Reservations.PathAdvanceSize

/-!
# The single-string comparison, with all marks retained

At least three failures force another ordinary vertex and a separator
isolate. These are the only additional hypotheses in the marked proof.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

theorem MissBatch.multiple_contacts (M : q.MissBatch H T J)
    (many : 3 ≤ (H \ q.trialEdges T J).card) :
    (∀ V ∈ M.singles, ∃ U ∈ J ∩ q.ordinary, V ≠ U) ∧
    ∃ W ∈ q.isolates J, ¬q.noOrdinaryTouch J W := by
  constructor
  · intro V hv
    by_contra! only
    have sub : H \ q.trialEdges T J ⊆ M.fiber V :=
      fun e he => mem_filter.mpr ⟨he,(only _ (M.valid e he).owner).symm⟩
    have lim := (card_le_card sub).trans (M.degree (M.sub (M.single_sub hv)))
    omega
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (H \ q.trialEdges T J).card by omega)
  obtain ⟨W,hw,uw⟩ := (M.valid e he).stake_chord
  exact ⟨W,(mem_filter.mp hw).1,fun h => h _ (M.valid e he).owner (q.neighbors_mem uw).2⟩

namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)
  (M : q.MissBatch (B.heavy J) (q.portion P.tree J) J)

theorem full_actual_net (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) :
    P.localGap A G J + qE*q.hardLoss J + B.completionCap J + ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) +
      (1+Paths.Global.T)*M.freeLoss + q.bridgeCreditAt J + q.directBudget J ≤
        (∑ U ∈ M.owners, M.rate U) + q.allMarks J := by
  have g := M.path.g
  have hj := g.rel
  have hb := (mem_filter.mp hj.1).1
  have hc := P.discount_count hs hj.1 hj.2.1
  rw [g.components M.path.base] at hc
  have h₀ := min_le_left (P.openCost A G J) (P.countCost A J)
  have he := skip_eq_cycles hj M.path.base
  rw [M.path.zero,Nat.cast_zero] at he
  conv_rhs at h₀ =>
    rw [openCost,gross,credits,B.active_net hj.1 hj.2.1,rankCost,g.size,Nat.add_sub_cancel,
      g.components M.path.base,show (P.discounted J).card = 0 by omega,he]
  simp only [Nat.cast_one,Nat.cast_zero,mul_zero] at h₀
  have ht := P.path_premium A G M hx hq
  rw [RegionalDirections.unused,TestBill.net,he,mul_zero] at ht
  have h₁ : B.prescribedLoss J + M.freeLoss ≤ P.baseBill A G J + q.hardLoss J +
      ∑ U ∈ M.owners, M.due U := by
    rw [baseBill,RegionalDirections.blockBill,dite_eq_left hj.1]
    exact M.ledger (A.blocks J hj.1) G hx hq (hsat J hj.1)
  rw [baseBill] at h₁
  rw [localGap,ite_eq_left hj.2,blockNet,RegionalDirections.unused,TestBill.net,he,mul_zero]
  rw [allMarks]
  simp only [MissBatch.rate,← mul_sum,markValue]
  linarith only [h₀,ht,mul_le_mul_of_nonneg_left h₁ tariff_values.2.1,
    B.refund_nn hb,q.pressureCredit_nn J,
    mul_nonneg qe_nonneg (q.hard_nn hx J)]

include M in
theorem straight_cut_all (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (many : 3 ≤ P.failures J) :
    P.localGap A G J ≤ q.cutDeficit J := by
  obtain ⟨somebody,W,wi,hw⟩ := M.multiple_contacts many
  obtain ⟨C⟩ := M.has_intervals
  linarith only [P.full_actual_net A G M hx hq hs hsat,C.turn_budget hx hq somebody,
    C.marked_completion hx hq wi hw]

theorem straight_marked_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (b : q.Straight (B.heavy J) (q.portion P.tree J) J) :
    P.localGap A G J ≤ q.cutDeficit J := by
  rcases le_or_gt (P.localGap A G J) 0 with small|pos
  · exact small.trans (q.cutDeficit_nn (mem_filter.mp b.g.rel.1).1)
  obtain ⟨N⟩ := b.has_batch
  have many := (P.failures_of_positive A G hx hq hs hf hsat hp b.g.rel.1 pos).2.1
  exact P.straight_cut_all A G N hx hq hs hsat (by omega)

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.straight_marked_paid
