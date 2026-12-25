import Reservations.SoftTodayWeights
import Reservations.SoftTodayAllowed
import Reservations.PathRegionalGain
import Reservations.PathOptimizedBases
import Reservations.PathChordPrices
import Reservations.PathDecision

/-!
# A hard-independent choice on the purchased block

All label prices come from the actual search. The predecessor credit is
the existing block account and the only additional payments are the
ordinary LP discount and the locked middle allowance.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
open Paths.Polygon.Problem (ρ ζ α)
set_option maxHeartbeats 5100000
set_option maxRecDepth 10000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J W : Finset (Piece n)}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n) (I : q.Indexing)

theorem select_repair (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hs : S.chords = q.ordinaryChords) (w : Piece n → ℝ)
    (h : ∀ i ∈ W, 0 < w i ∧ w i ≤ (A.blocks J hj).dirs.weight G i) :
    ∃ b : q.HardChoice (q.portion P.tree J) J, ∃ r : b.Release, b.selected ⊆ W ∧
      ∀ F : Finset (Piece n), (∀ j ∈ W, j ∉ F) → (∀ i ∈ b.selected, b.after i ∉ F) →
      ζ*(∑ i ∈ W, w i) ≤ P.prior A G J +
        ((∑ e ∈ q.portion (q.F \ q.prescribedPool) J, Incidence.mass x q.U e *
          S.book.discount P.layers e) +
          α*(∑ e ∈ B.locked J, (1-q.cap e)*(ρ-min ρ (S.book.premium (P.labels e))))) +
        (∑ i ∈ b.selected, I.earned S.book (q.portion P.tree J) J b.selected
          b.before b.after w P.labels (r.repair F P.labels) i) := by
  have hb := (mem_filter.mp hj).1
  let tree := P.atTree hb
  have keeps := B.fixed_on A.extendsFixed hb
  have known : B.heavy J ⊆ B.prescribed := (B.fixed_partial hb).trans subset_union_left
  have quote : S.book = q.quotations ((q.F \ q.heavyEdges).filter
      (fun e => ∀ i ∈ e, q.U i ∈ q.ordinary)) S.tracking S.nonneg := by
    simp only [PriceSeed.book,hs,ordinaryChords]
  obtain ⟨p,t,cand,info,D,sub,sp,pays⟩ := (A.blocks J hj).assigned_selection G I S.book
    hx hq tree hj keeps known w h quote P.layers
  let b : q.HardChoice (q.portion P.tree J) J :=
    ⟨D,p,t,cand.restrict sub,sp,fun _ hi => (info _ (sub hi)).1,
      fun _ hi => cand.adj_later (sub hi) tree.connect,fun _ hi => (info _ (sub hi)).2⟩
  obtain ⟨r⟩ := b.release tree
  refine ⟨b,r,sub,?_⟩
  intro F away after
  have cal := pays _ (r.survives tree (fun i hi => ⟨cand.sub hi,(info _ hi).1⟩) after away)
  rw [prior,RegionalDirections.priorAt,dite_eq_left hj,BlockTrees.locked]
  rw [add_assoc _ (α*_) _,add_comm (α*_)] at cal
  exact cal

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.select_repair
