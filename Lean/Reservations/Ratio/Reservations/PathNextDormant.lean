import Reservations.PathNextLanding
import Reservations.SoftNextSixOnly

/-!
# §6.7. A missed internal edge forces an intact non-circuit string
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

include A in
theorem dormant_count (_hx : x ∈ subtourLP n) (_hq : q.Full) (hj : q.relevant J)
    (hi : 1 ≤ P.innerFailures J) :
    liveCount B J < (q.unbroken (B.heavy J) J).card := by
  have hb := (mem_filter.mp hj.1).1
  have hh := B.basis J hb
  have ht := q.portion_forest A.tree hb
  have keep := B.fixed_on A.extendsFixed hb
  obtain ⟨e,he⟩ := card_pos.mp hi
  obtain ⟨he,hf⟩ := mem_sdiff.mp he
  obtain ⟨he,hI⟩ := mem_inter.mp he
  have den := dense_cover hj.1 hh ht keep (mem_filter.mpr ⟨he,.inr hf⟩)
  obtain ⟨U,hu,hn⟩ := mem_biUnion.mp ((mem_union.mp den).resolve_left
    (fun h => (mem_sdiff.mp h).2 hI))
  have hv : q.valence (B.heavy J) U < q.valence (q.portion P.tree J) U := by
    rw [flags] at hn
    split at hn
    next h => exact h.2.resolve_left (not_not.mpr (mem_inter.mp hu).2)
    exact (notMem_empty _ hn).elim
  have ha := (q.circuit J).dormant hj hh ht keep (mem_image_of_mem _ hu)
    (cluster_self _ hu) hv
  have hs : (q.circuit J).liveStrings (B.heavy J) ⊆ q.unbroken (B.heavy J) J :=
    filter_subset _ _
  exact card_lt_card ⟨hs,fun h => (mem_sdiff.mp ha).2 (h (mem_sdiff.mp ha).1)⟩

include A in
theorem two_unbroken_joint (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (three : 3 ≤ (q.terminals J).card) (hi : 1 ≤ P.innerFailures J)
    (hz : 1 ≤ q.cycles J) (few : (q.unbroken (B.heavy J) J).card ≤ 2) :
    P.failures J + ((q.terminals J).card - (q.isolates J).card) + P.terminalCount J ≤
      q.cycles J + 2*((q.terminals J).card - (q.isolates J).card -
        2*(q.heavyClasses (B.heavy J) J).card + (q.heavyClasses (B.heavy J) J).card) +
        4*((q.heavyClasses (B.heavy J) J).card-1) + 2*(q.isolates J).card := by
  have hh := P.order.priority hx hq J (mem_filter.mp hj.1).1
  have h₁ : 1 ≤ liveCount B J := card_pos.mpr ((q.circuit J).live_exists hj hh hz)
  have h₂ := P.dormant_count A hx hq hj hi
  have he : liveCount B J = 1 := by omega
  exact P.all_terminal_joint A hx hq hj fun _ hv =>
    (q.circuit J).all_large_or_leaf hj hh three he few hv

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.dormant_count
