import Reservations.PathRunDispatch

/-!
# Section 6, a base reply for every constructed path family

Return the searched labels themselves with no final-tree reservations.
This supplies a genuine simultaneous tour without asserting anything
about the required positive score. Improved replies use the same
assembly theorem with the local reservation kits.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Route Schedules
set_option maxHeartbeats 2900000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}

namespace Bands.Region.Schedule.PriceRun
variable {R : d.Region} {q : Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B)

def unedited : Kit n :=
  ∑ J ∈ q.blocks.blocks, (copies (q.portion P.tree J) P.labels,0)

theorem valid (G : Edges n) : q.FinalKit G P.unedited := by
  refine q.assemble_blocks (fun J hj => OnTree.plain ?_ G)
  exact ⟨hj,q.portion_forest ⟨P.search.sub,P.search.forest,P.search.complete⟩ hj,
    fun _ he => P.bought.label _ (mem_inter.mp he).1⟩

theorem charge : Charge c c x P.unedited ≤ P.paid := by
  rw [unedited,map_sum]
  simp only [charge_no_test,cost_copies]
  rw [q.portion_sum P.search.sub (fun e => c (P.labels e))]
  refine sum_le_sum fun e he => le_add_of_nonneg_right ?_
  exact ite_nonneg (mul_nonneg (d.positive R.level).le (S.nonneg _)) le_rfl

end Bands.Region.Schedule.PriceRun

namespace Grid.PriceFamily
variable {L : d.Schedules hx} {S : ∀ R, (L.localPlan R).PriceSeed} (P : PriceFamily L S)
  {H : d.Region → Edges n} (A : PairRun L H)

def baseReply : Reply L :=
  ⟨fun R _ => (P.search R).unedited,fun R G => (P.search R).valid G⟩

theorem base_paid : A.finalCharges P.baseReply ≤ P.paid :=
  sum_le_sum fun R _ => (P.search R).charge

theorem PairRun.paid_ge : A.charges ≤ A.paid := by
  refine sum_le_sum fun R _ => le_add_of_nonneg_right ?_
  unfold cost
  refine Multiset.sum_nonneg ?_
  intro y hy
  obtain ⟨e,_,rfl⟩ := Multiset.mem_map.mp hy
  exact mul_nonneg (d.positive R.level).le
    (mul_nonneg quoted_B_nn (L.below_nn _ _))

end Grid.PriceFamily
end Reservations
