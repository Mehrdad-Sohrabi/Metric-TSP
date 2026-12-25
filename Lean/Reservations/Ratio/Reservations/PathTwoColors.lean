import Reservations.PathDecision

/-!
# Section 6.3, the two colors of the hard conflicts

For reservations whose menus go only to the successor, all conflicts
are edges of the original local forest. A heavier color class keeps
at least half of the available weight.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Search Route
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)

theorem half_color (F : Finset (Piece n)) (w : Piece n → ℝ) :
    ∃ D ⊆ F, (∀ U ∈ D, ∀ V ∈ D, ¬(q.indexed P.tree).Adj U V) ∧
      (∑ U ∈ F, w U)/2 ≤ ∑ U ∈ D, w U := by
  let a := (q.indexed_forest P.search.forest).coloringTwo
  let H := F.filter fun U => a U = 0
  let K := F.filter fun U => a U ≠ 0
  have eq : (∑ U ∈ H, w U) + (∑ U ∈ K, w U) = ∑ U ∈ F, w U :=
    sum_filter_add_sum_filter_not F (fun U => a U = 0) w
  rcases le_total (∑ U ∈ H, w U) (∑ U ∈ K, w U) with h|h
  · refine ⟨K,filter_subset _ _,?_,by linarith only [eq,h]⟩
    intro U hu V hv he
    have h₁ : a U ≠ 0 := (mem_filter.mp hu).2
    have h₂ : a V ≠ 0 := (mem_filter.mp hv).2
    exact a.valid he (by omega)
  refine ⟨H,filter_subset _ _,?_,by linarith only [eq,h]⟩
  intro U hu V hv he
  exact a.valid he ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)

end Reservations.Bands.Region.Schedule.PriceRun
