import Reservations.OriginalCells
import Reservations.TreeLedger
import Reservations.Purchase

/-!
# From the completed trees to the physical purchase hypotheses

Any two primary labels on a link may differ. The merger certificate
spans the same cell for both and for every other allowed choice.
-/
noncomputable section
namespace Reservations.Grid
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price Purchase
set_option maxHeartbeats 2400000

variable {n : ℕ} {I C : Type} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {K : Labels n}

theorem Merger.original {pool : I → Labels n} {least : I → Label n} {buy : C → Buy n I}
    {U : Piece n} (h : Merger pool U) (base : ∀ i, least i ∈ pool i)
    (support : ∀ i j t e, buy j = .primary (i,t) e → e ∈ pool i) :
    Original buy least ↑U := by
  induction h with
  | point u =>
    rw [coe_singleton]
    exact .singleton u
  | @join A B i _ _ sep all a b =>
    have he {e} (h : e ∈ pool i) : Cover.Joins e ↑A ↑B := by
      obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp (all h)).2
      exact ⟨u,hu,v,hv,fun eq => disjoint_left.mp sep (eq ▸ hu) hv,rfl⟩
    rw [coe_union]
    exact .merge i a b (he (base i)) fun j t e h => he (support i j t e h)

namespace TreeFamily
variable (A : TreeFamily L) (hc : IsMetric c) (hK : IsKruskal (-c) K)

def links := (A.common K).links L hc hK

theorem link_count (hn : 1 ≤ n) : (A.links hc hK).count + 1 = n := A.size hn hc hK

theorem link_off (i) : ¬((A.links hc hK).least i).IsDiag :=
  A.pool_off hK i (A.pool_nonempty K i)

theorem link_path :
    (A.links hc hK).path = ∑ R : d.Region, R.price * A.localLoss R :=
  A.path (zeros c K) (fun _ h => (mem_filter.mp h).2) hc hK

theorem link_original (hn : 1 ≤ n) (buy : C → Buy n (Fin (A.links hc hK).count))
    (support : ∀ i j t e, buy j = .primary (i,t) e → e ∈ A.pool K i) :
    Original buy (A.links hc hK).least Set.univ := by
  rw [← Finset.coe_univ]
  exact (A.merger hn hc hK).original (A.pool_nonempty K) support

theorem primary_good {i : Fin (A.links hc hK).count} {t} {e : Label n}
    (he : e ∈ A.pool K i) : (Buy.primary (i,t) e).Good c (A.links hc hK).least :=
  ⟨A.pool_off hK i he,Link.minimal he⟩

include hc hK

/-- Every allowed transversal spans each original cell internally. -/
theorem cell_transversal {j : ℤ} {U : Piece n} (h : d.Cell j U)
    {f : Fin (A.common K).count → Label n} (hf : ∀ i, f i ∈ A.pool K i) :
    ∀ u ∈ U, ∀ v ∈ U, (edgeGraph (univ.image f ∩ insideEdges U)).Reachable u v :=
  (A.merger_cell hc hK h).internal hf

/-- Across the whole family each admissible label belongs to at most
one link. This also covers free edges and removed children. -/
theorem pool_disjoint (hn : 1 ≤ n) :
    (↑(univ : Finset (Fin (A.common K).count)) : Set _).PairwiseDisjoint (A.pool K) := by
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro e hi hj
  let f := fun k => if k = i ∨ k = j then e else ((A.common K).link k).cheapest
  have hf (k) : f k ∈ A.pool K k := by
    unfold f
    split
    · rename_i h
      rcases h with rfl|rfl
      · exact hi
      exact hj
    exact A.pool_nonempty K k
  exact ne ((A.transversal hn hc hK hf).2 (by simp [f]))

end TreeFamily
end Reservations.Grid
