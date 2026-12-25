import Reservations.PathTwoPairing
import Reservations.PathUnused

/-!
# Applying the skipped-link groups to the actual price search

Every test in a two-terminal active complex block is taken when
available. Every other heavy link belongs to a group, with its charge
funded by a no-cheaper omitted end. Thus the ungrouped cost vanishes.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T : Labels q.final.card}
  {S : q.PriceSeed} {B : q.BlockTrees}

def RegionalDirections.Parallel (A : RegionalDirections B T) :=
  ∀ J, ∀ hj : q.relevant J, (q.terminals J).card = 2 →
    (A.blocks J hj.1).group = (A.blocks J hj.1).dirs.untested

theorem RegionalDirections.beyond_zero (A : RegionalDirections B T) (G : Edges n)
    (hp : A.Parallel) (hj : q.relevant J) (ht : (q.terminals J).card = 2) :
    (A.blockBill G J).beyond = 0 := by
  simp [RegionalDirections.blockBill,hj.1,OrientedBlock.bill,hp J hj ht,
    HeavyDirections.beyond,HeavyDirections.flat,HeavyDirections.assigned,
    HeavyDirections.rest,HeavyDirections.pending]

namespace PriceRun
variable (P : PriceRun S B)

theorem reserve_block (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    ∃ b : q.OrientedBlock J (B.heavy J) (q.portion P.tree J),
      Nonempty (b.Payers S.book) ∧ b.dirs.Saturated ∧ b.bypass = J ∧
        (q.relevant J → (q.terminals J).card = 2 → b.group = b.dirs.untested) := by
  have hb := (mem_filter.mp hj).1
  have h := P.order.priority hx hq J hb
  have ht : Forest P.tree q.F := ⟨P.search.sub,P.search.forest,P.search.complete⟩
  have hs : B.fixed ⊆ P.tree := subset_union_left.trans P.contains
  have ht' := q.portion_forest ht hb
  have hs' := B.fixed_on hs hb
  obtain ⟨A,hA⟩ := HeavyDirections.saturate hj h ht' hs'
  by_cases hm : q.relevant J ∧ (q.terminals J).card = 2
  · obtain ⟨D⟩ := q.two_pairing hm.1 hm.2 h ht' hs' A hA
    exact ⟨D.applyTo hj h.1 (fun _ => ∅) J,⟨D.funding hx hq hj (P.order J hb) _ _⟩,
      hA,rfl,fun _ _ => rfl⟩
  refine ⟨OrientedBlock.plain A (fun _ => ∅) J,⟨OrientedBlock.no_groups ?_⟩,hA,rfl,
    fun h₁ h₂ => (hm ⟨h₁,h₂⟩).elim⟩
  simp [OrientedBlock.groupEdges,OrientedBlock.plain,HeavyDirections.grouped]

theorem reserve (hx : x ∈ subtourLP n) (hq : q.Full) :
    ∃ A : RegionalDirections B P.tree, A.funded S.book ∧ A.Saturated ∧ A.AllShares ∧ A.Parallel := by
  have ht : Forest P.tree q.F := ⟨P.search.sub,P.search.forest,P.search.complete⟩
  have hs : B.fixed ⊆ P.tree := subset_union_left.trans P.contains
  choose b hf ha hb hp using fun J (hj : J ∈ q.cyclic) => P.reserve_block hx hq hj
  exact ⟨⟨ht,hs,b⟩,hf,ha,hb,fun J hj => hp J hj.1 hj⟩

variable (A : RegionalDirections B P.tree) (G : Edges n)

theorem two_zero (hs : S.Ordinary) (hj : q.relevant J) (ht : (q.terminals J).card = 2) :
    B.netCompletion J = 0 ∧ (P.discounted J).card = 0 ∧ BlockTrees.rankCost q J = 0 := by
  have hb := (mem_filter.mp hj.1).1
  have h := q.full_in_two hj ht (B.basis _ hb) (B.best _ hb).toForest (B.best _ hb).keeps
  have he := q.completion_count hj.1 (B.basis _ hb) (B.best _ hb).toForest (B.best _ hb).keeps
  simp [h] at he
  have hd := P.discount_count hs hj.1 hj.2.1
  refine ⟨?_,by omega,by simp [BlockTrees.rankCost,ht]⟩
  simp [BlockTrees.netCompletion,hj.2.1,BlockTrees.remainingRank,BlockTrees.completionCap,h]

theorem parallel_net (hs : S.Ordinary) (hp : A.Parallel)
    (hj : q.relevant J) (ht : (q.terminals J).card = 2) :
    P.blockNet A G J + A.unused G J + B.refund J + qE*q.hardLoss J + q.directBudget J ≤
    2*(Column.f:ℝ)*(q.cycles J:ℝ) + q.allMarks J := by
  obtain ⟨h₁,h₂,h₃⟩ := P.two_zero hs hj ht
  have h := min_le_left (P.openCost A G J) (P.countCost A J)
  unfold blockNet allMarks markValue
  rw [openCost,gross,credits,h₁,h₂,h₃,A.beyond_zero G hp hj ht,
    skip_eq_cycles hj (B.basis _ (mem_filter.mp hj.1).1),Nat.cast_zero] at h ⊢
  linarith only [h]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.reserve
#print axioms Reservations.Bands.Region.Schedule.PriceRun.parallel_net
