import Reservations.PathReleaseSet
import Reservations.PathDecisionExists

/-!
# Section 6.3, comparing block responses after all earlier parities

For an edited block the baseline response has kept both sides of
the bypass. Further releases can occur anywhere on those sides.
Elsewhere also compare to starting with the full unedited block,
so a purely two-color selection is available before any thirds.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Search Route
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {B : q.BlockTrees} {S : q.PriceSeed}
  {P : PriceRun S B} {A : RegionalDirections B P.tree} {G : Edges n}
  {U V : Piece n} {e : Label q.final.card}

namespace Decision
variable (D : P.Decision A G J)

def trials (U : Piece n) : Finset ℝ :=
  insert 0 (((J ×ˢ D.pay).filter fun p => D.May U p.1 p.2).image
    fun p => P.releaseValue U p.1 p.2)

def value (U) := (D.trials U).max' (insert_nonempty _ _)

theorem value_nn (U) : 0 ≤ D.value U :=
  Finset.le_max' _ _ (mem_insert_self _ _)

theorem May.credit_le {D : P.Decision A G J} (h : D.May U V e) :
    P.releaseValue U V e ≤ D.value U :=
  Finset.le_max' (D.trials U) (P.releaseValue U V e) (mem_insert_of_mem (mem_image.mpr ⟨(V,e),
    mem_filter.mpr ⟨mem_product.mpr ⟨h.there,h.charged⟩,h⟩,rfl⟩))

theorem attain {U} (hp : 0 < D.value U) :
    ∃ V e, D.May U V e ∧ D.value U ≤ P.releaseValue U V e := by
  have hm : D.value U ∈ D.trials U := max'_mem _ _
  obtain ⟨⟨V,e⟩,he,eq⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left hp.ne')
  exact ⟨V,e,(mem_filter.mp he).2,eq.ge⟩

def boosted := P.credit J D.kit + (∑ U ∈ J, D.value U)/2

theorem no_loss : P.credit J D.kit ≤ D.boosted :=
  le_add_of_nonneg_right (div_nonneg (sum_nonneg fun U _ => D.value_nn U) (by norm_num))

theorem improve (hj : J ∈ q.blocks.blocks) :
    ∃ D' : P.Decision A G J, D.boosted ≤ P.credit J D'.kit := by
  obtain ⟨D',hd⟩ := D.release_half hj (J.filter fun U => 0 < D.value U) D.value
    (fun U hu => D.attain (mem_filter.mp hu).2)
  have hh : (∑ U ∈ J.filter (fun U => 0 < D.value U), D.value U) =
      ∑ U ∈ J, D.value U := by
    refine sum_subset (filter_subset _ _) fun U hu hn => ?_
    exact le_antisymm (le_of_not_gt (fun hp => hn (mem_filter.mpr ⟨hu,hp⟩))) (D.value_nn _)
  rw [hh] at hd
  exact ⟨D',hd⟩

end Decision
end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.Decision.improve
