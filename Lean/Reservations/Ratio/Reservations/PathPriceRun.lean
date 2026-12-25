import Reservations.PathGroupedCycles
import Reservations.PathOrientedInputs

/-!
# Section 6, constructing both searches at the manuscript stop

The seed specifies which adjacencies are discounted and the
nonnegative descendant prices on original labels. Both forests, the
prescribed labels and the connection-price layers are constructed.
The comparison is simultaneous over orientations and earlier edges.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Polygon.Problem Paths.Search Paths.Graphic Paths.Global
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children)

def paperStop : ℝ := ρ+Bprime

theorem paper_stop_le : ρ ≤ paperStop := by
  refine le_add_of_nonneg_right ?_
  unfold Bprime
  exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.chi*Column.B)

structure PriceSeed where
  chords : Labels q.final.card
  tracking : Vec n
  nonneg : ∀ b, 0 ≤ tracking b

variable {q} (S : q.PriceSeed)

def PriceSeed.book := q.quotations S.chords S.tracking S.nonneg

structure PriceRun (B : q.BlockTrees) where
  tree : Labels q.final.card
  labels : Label q.final.card → Label n
  layers : Prices q.F (S.book.rate B.prescribed paperStop) paperStop
  order : B.Ordered S.book
  search : SearchTree q.F (S.book.rate B.prescribed paperStop) tree
  contains : B.prescribed ⊆ tree
  bought : q.Purchases S.book B.prescribed tree paperStop labels S.tracking

namespace PriceRun
variable {S} {B : q.BlockTrees} (P : PriceRun S B)

def paid := ∑ e ∈ P.tree,
  q.trackedCost c S.tracking R.price S.book B.prescribed paperStop e (P.labels e)

def selected : ℝ := (q.selectedChords S.book B.prescribed P.tree paperStop).card
def chordSaving := B.savings S.book P.layers
def previous (A : RegionalDirections B P.tree) (G : Edges n) := A.preSaving G S.book P.labels

def Bound := ∀ (A : RegionalDirections B P.tree) (G : Edges n), A.funded S.book →
  P.paid + R.price*(paperStop*q.attachmentCount + P.chordSaving + P.previous A G) ≤
    R.price*(B.common S.book P.tree paperStop +
      ρ*((A.regionBill G).net + q.QO + q.QC + ∑ U ∈ q.final, q.heavyInc U))

theorem get_assignment (hx : x ∈ subtourLP n) (hq : q.Full)
    (main : Finset (Piece n) → Piece n → Finset (Piece n))
    (bypass : Finset (Piece n) → Finset (Piece n)) :
    ∃ A : RegionalDirections B P.tree, A.funded S.book :=
  RegionalDirections.funded_exists B S.book (P.order.priority hx hq)
    ⟨P.search.sub,P.search.forest,P.search.complete⟩ (subset_union_left.trans P.contains) main bypass

end PriceRun

theorem PriceSeed.run (hx : x ∈ subtourLP n) (hq : q.Full) :
    ∃ B : q.BlockTrees, ∃ P : PriceRun S B, P.Bound := by
  obtain ⟨B,hB⟩ := q.ordered_trees S.book
  obtain ⟨g,T,l,hT,hs,hl,h⟩ := B.priced_tree hx hq paper_stop_le S.chords S.tracking S.nonneg
  exact ⟨B,⟨T,l,g,hB,hT,hs,hl⟩,h⟩

end Reservations.Bands.Region.Schedule
