import Reservations.CloudEndBonusStack
import Reservations.CloudEndBonusSupport

/-! # End and reversal charges share the same ordinary losses -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J E F : Finset (Piece n)} {U V W X Y Z : Piece n}
  {H T : Labels q.final.card}

namespace BranchBatch.TracePlan
variable {M : q.BranchBatch H T J} (A : M.TracePlan)


theorem shared_loss (hx : x ∈ subtourLP n) (many : 3 ≤ (q.twoTerminals J).card)
    (hE : E ⊆ q.marked J \ q.isolates J) (hF : F ⊆ J ∩ q.ordinary)
    (p : Piece n → Piece n)
    (hp : ∀ W ∈ E, p W ∈ usable R.graph J W ∧ p W ∈ F)
    (hr : ∀ W ∈ A.reversals, A.peer W ∈ F)
    (hb : ∀ W ∈ A.bonusEnds E, p W ∈ A.boosters ∧ A.peer (p W) = W) :
    (∑ W ∈ E, q.loss (p W)) + (∑ W ∈ A.reversals, q.loss (A.peer W)) +
      (∑ W ∈ A.bonusEnds E, q.loss (p W)) ≤ 2*(∑ U ∈ F, q.loss U) := by
  have apart : Disjoint E A.reversals := by
    refine disjoint_left.mpr fun W hw hu => ?_
    exact (mem_sdiff.mp (q.mark_terminal_base J (mem_sdiff.mp (hE hw)).1)).2
      (mem_inter.mp (A.picked (mem_filter.mp hu).1).owner).2
  have ends (W) (hw : W ∈ E) : p W ∈ F ∧ W ∈ usable R.graph J (p W) :=
    ⟨(hp W hw).2,usable_symm (mem_filter.mp (mem_sdiff.mp (hE hw)).1).1 (hp W hw).1⟩
  have revs (W) (hw : W ∈ A.reversals) : A.peer W ∈ F ∧ W ∈ usable R.graph J (A.peer W) := by
    have a := A.picked (mem_filter.mp hw).1
    exact ⟨hr W hw,usable_symm (mem_inter.mp a.owner).1 a.usable_link⟩
  refine bonus_assignment (B:=A.bonusEnds E) (G:=R.graph) (J:=J) (F:=F)
    (p:=p) (peer:=A.peer) (loss:=q.loss) apart inter_subset_left
    (fun _ hu => q.ordinary_degree (mem_filter.mp M.path.rel.1).1
      (mem_inter.mp (hF hu)).1 (mem_inter.mp (hF hu)).2)
    (fun _ hu => q.loss_nn hx (q.ordinary_final (mem_inter.mp (hF hu)).2))
    ends revs ?_ (fun W hw => (mem_sdiff.mp (hb W hw).1).2)
  intro W hw V hv vw
  have we := (mem_inter.mp hw).1
  exact one_terminal_neighbor many (mem_sdiff.mp (mem_sdiff.mp (hb W hw).1).1).1
    (mark_two hE hv) (mark_two hE we) vw (ends W we).2

theorem shared_account (hx : x ∈ subtourLP n) (hq : q.Full)
    (many : 3 ≤ (q.twoTerminals J).card) (hE : E ⊆ q.marked J \ q.isolates J)
    (hF : F ⊆ J ∩ q.ordinary)
    (complete : ∀ W ∈ E, ∀ U ∈ usable R.graph J W, U ∈ q.ordinary → U ∈ F)
    (hr : ∀ W ∈ A.reversals, A.peer W ∈ F) :
    0.065*(∑ W ∈ E, q.height J W) +
      0.2*(Paths.Price.bp:ℝ)*(∑ W ∈ A.reversals, q.loss (A.peer W)) ≤
      qE*(∑ U ∈ F, q.loss U) + 0.08*(∑ W ∈ E, (cutSum x W-2)) +
      0.00955*((E \ A.bonusEnds E).card:ℝ) := by
  obtain ⟨p,hp,hb⟩ := A.bonus_choice hE
  have hj := M.path.rel.1
  have data (W) (hw : W ∈ E) :
      W ∈ q.marked J ∧ ¬q.isolate J W ∧ p W ∈ usable R.graph J W ∧ p W ∈ q.ordinary :=
    ⟨(mem_sdiff.mp (hE hw)).1,fun h => (mem_sdiff.mp (hE hw)).2
      (mem_filter.mpr ⟨q.mark_terminal_base J (mem_sdiff.mp (hE hw)).1,h⟩),hp W hw⟩
  let K := A.bonusEnds E
  have sub : K ⊆ E := inter_subset_left
  have balance := A.shared_loss hx many hE hF p
    (fun W hw => ⟨(hp W hw).1,complete W hw _ (hp W hw).1 (hp W hw).2⟩) hr hb
  have high := (q.ends_paid hx hq hj K p (fun W hw => data W (sub hw))).2
  have low := (q.ends_paid hx hq hj (E \ K) p (fun W hw => data W (mem_sdiff.mp hw).1)).1
  have rev : 0 ≤ ∑ U ∈ A.reversals, q.loss (A.peer U) :=
    sum_nonneg fun W hw => q.loss_nn hx (q.ordinary_final (mem_inter.mp (hF (hr W hw))).2)
  have first : 0 ≤ ∑ W ∈ K, q.loss (p W) :=
    sum_nonneg fun W hw => q.loss_nn hx (q.ordinary_final (hp W (sub hw)).2)
  have cost : 0 ≤ ∑ U ∈ F, q.loss U :=
    sum_nonneg fun U hu => q.loss_nn hx (q.ordinary_final (mem_inter.mp (hF hu)).2)
  have nn (W) (hw : W ∈ E) : 0 ≤ cutSum x W-2 :=
    R.child_excess hx (q.final_sub (q.blocks.sub _ (mem_filter.mp hj).1 (mem_filter.mp (data W hw).1).1))
  exact bonus_account (h:=q.height J) (loss:=fun W => q.loss (p W)) (ex:=fun W => cutSum x W-2)
    sub balance high low (fun W _ => (q.height_range hx hq hj W).2) nn first rev cost

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.shared_account
