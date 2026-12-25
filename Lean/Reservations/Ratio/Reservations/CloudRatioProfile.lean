import Reservations.CloudRatioPrice
import Reservations.CloudAcyclicStops
import Reservations.CloudCycleBounds
import Reservations.PathAdvanceBranchPaid

/-! # Counting the unspent terminal charges in each block

The exceptional labels and visible stops are common to all height layers.
Every unmarked non-isolated terminal is uncounted in each such layer, so
the bound from the unmarked stops also applies to the layer count. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
open DensityTest
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

private theorem profile_counts {t k p d z L y E F g b : ℕ}
    (classes : 2*k + p ≤ t) (ht : 3 ≤ t - p) (hp : 2 ≤ p)
    (disc : d + 1 ≤ k) (hz : 1 ≤ z) (hl : 1 ≤ L)
    (main : L ≤ t-p-2*k+y+(if k=1 then 1 else 0))
    (paid : E+y ≤ 2*(t-p-2*k)+4*(k-1)+2*z)
    (refined : E+y ≤ 2*(t-p-2*k)+4*(k-1)+z+min (min L g) b)
    (seen : F+y ≤ 2*(t-p-2*k)+4*(k-1))
    (few : F+2*L+2*y ≤ 2*(t-p-2*k)+4*(k-1)+2*k)
    (total : F ≤ p) :
    let a := (t:ℤ)-p-2*k
    let U := 2*a+4*((k:ℤ)-1)+2*z-E
    let V := 2*a+4*((k:ℤ)-1)-F
    Profile a k p d z L y U V ∧
      ∀ j : ℕ, b ≤ j → (y:ℤ)+z-j ≤ U := by
  dsimp only
  have hL := (min_le_left (min L g) b).trans (min_le_left L g)
  have hb := min_le_right (min L g) b
  constructor
  · constructor <;> try omega
    split at main <;> split <;> omega
  · intro j hj
    omega

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T : Labels q.final.card}

namespace BranchBatch
variable (N : q.BranchBatch H T J)

def exceptionBalance : ℤ :=
  2*q.spare H J + 4*(((q.heavyClasses H J).card:ℤ)-1) + 2*q.cycles J -
    ((∑ U ∈ N.owners, (N.exceptional U).card : ℕ) : ℤ)

def visibleBalance : ℤ :=
  2*q.spare H J + 4*(((q.heavyClasses H J).card:ℤ)-1) - N.visibleStops.card

end BranchBatch

namespace PriceRun
variable {D : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun D B)
  (N : q.BranchBatch (B.heavy J) (q.portion P.tree J) J)

theorem densityProfile (hs : D.Ordinary) (ht : 3 ≤ (q.twoTerminals J).card)
    (hp : 2 ≤ (q.isolates J).card) (hz : 1 ≤ q.cycles J) :
    Profile (q.spare (B.heavy J) J) (q.heavyClasses (B.heavy J) J).card
      (q.isolates J).card (P.discounted J).card (q.cycles J) (liveCount B J)
      (P.mainCount J) N.exceptionBalance N.visibleBalance ∧
    ∀ w, (P.mainCount J:ℤ) + q.cycles J - (q.uncountedHeavy J w).card ≤
      N.exceptionBalance := by
  have hj := N.path.rel
  have t : (q.twoTerminals J).card + (q.isolates J).card = (q.terminals J).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  obtain ⟨refined,seen⟩ := N.refined_counts (q.circuit J) (by omega)
  have paid := (Nat.add_le_add_right N.exceptions_le
    (q.mainTerminals (B.heavy J) (q.portion P.tree J) J).card).trans N.path.main_referrals.1
  have total : N.visibleStops.card ≤ (q.isolates J).card :=
    (card_le_card (show N.visibleStops ⊆ N.claimants from filter_subset _ _)).trans N.claim_count
  obtain ⟨prof,all⟩ := profile_counts
    (q.classes_bound hj.1 N.path.base (q.relevant_two hj)) (by omega) hp
    (P.discount_count hs hj.1 hj.2.1) hz
    (card_pos.mpr ((q.circuit J).live_exists hj N.path.first hz))
    (N.path.live_main_bound (q.circuit J)) paid refined seen
    (N.main_visible (q.circuit J)) total
  refine ⟨prof,fun w => all (q.uncountedHeavy J w).card (card_le_card ?_)⟩
  intro U hu
  obtain ⟨hU,unmarked⟩ := mem_sdiff.mp hu
  obtain ⟨terminal,heavy⟩ := mem_sdiff.mp hU
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨terminal, fun counted =>
    unmarked (mem_filter.mp counted).1⟩,heavy⟩

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.densityProfile
