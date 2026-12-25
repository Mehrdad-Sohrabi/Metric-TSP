import Reservations.PathFundedSearch

/-!
# Section 6.4, priced path links after the orientation

The search and label choices are made once, before specifying tests,
group assignments, earlier incidences or bypasses. The price bound then
applies simultaneously to all funded orientations of that same tree.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing SimpleGraph
open Paths.Polygon.Problem Paths.Search Paths.Graphic
set_option maxHeartbeats 3000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} (B : q.BlockTrees) (Q : Book q.F q.U)
  {stop : ℝ} {T : Labels q.final.card}

theorem RegionalDirections.funded_exists (hp : B.Priority) (ht : Forest T q.F) (hs : B.fixed ⊆ T)
    (main : Finset (Piece n) → Piece n → Finset (Piece n))
    (bypass : Finset (Piece n) → Finset (Piece n)) :
    ∃ A : RegionalDirections B T, A.funded Q := by
  have h (J) (hj : J ∈ q.cyclic) : Nonempty (q.HeavyDirections J (B.heavy J) (q.portion T J)) :=
    q.directions_exist hj (hp J (mem_filter.mp hj).1) (q.portion_forest ht (mem_filter.mp hj).1)
      (B.fixed_on hs (mem_filter.mp hj).1)
  refine ⟨⟨ht,hs,fun J hj => OrientedBlock.plain (Classical.choice (h J hj)) (main J) (bypass J)⟩,?_⟩
  intro J hj
  exact ⟨OrientedBlock.no_groups (by
    simp [OrientedBlock.groupEdges,OrientedBlock.plain,HeavyDirections.grouped])⟩

theorem BlockTrees.priced_tree (hx : x ∈ subtourLP n) (hq : q.Full) (hs : ρ ≤ stop)
    (chords : Labels q.final.card) (t : Vec n) (ht : ∀ b, 0 ≤ t b) :
    let Q := q.quotations chords t ht
    ∃ g : Prices q.F (Q.rate B.prescribed stop) stop, ∃ T l,
      SearchTree q.F (Q.rate B.prescribed stop) T ∧ B.prescribed ⊆ T ∧
      q.Purchases Q B.prescribed T stop l t ∧
      ∀ (A : RegionalDirections B T) (G : Edges n), A.funded Q →
      (∑ e ∈ T, q.trackedCost c t R.price Q B.prescribed stop e (l e)) +
      R.price*(stop*q.attachmentCount + B.savings Q g + A.preSaving G Q l) ≤
        R.price*(B.common Q T stop +
          ρ * ((A.regionBill G).net + q.QO + q.QC + ∑ U ∈ q.final, q.heavyInc U)) := by
  let Q := q.quotations chords t ht
  obtain ⟨g,T,l,hT,hsub,hl,hprice⟩ := B.search hx hq hs chords t ht
  refine ⟨g,T,l,hT,hsub,hl,?_⟩
  intro A G hf
  have h := mul_le_mul_of_nonneg_left
    (A.regional_premium G Q l hx hq hf) (show 0 ≤ R.price from (d.positive R.level).le)
  dsimp only [Q] at h
  linarith only [hprice,h]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BlockTrees.priced_tree
