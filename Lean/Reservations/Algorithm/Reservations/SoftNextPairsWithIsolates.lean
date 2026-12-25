import Reservations.SoftNextSinglePair

/-! # Pair classes with arbitrary isolated terminals -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K M : Finset (Piece n)}
  {H T : Labels q.final.card} {B : q.BlockTrees} {S : q.PriceSeed}
  {p r u v w a b : Piece n}

theorem cluster_is_heavy (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hu : u ∈ J) (ni : u ∉ q.isolates J) :
    cluster (q.indexed H) J u ∈ q.heavyClasses H J := by
  refine mem_selected.mpr ⟨mem_image_of_mem _ hu,?_⟩
  by_contra h
  have small : cluster (q.indexed H) J u ⊆ q.terminals J :=
    fun y hy => by_contra fun n => h ⟨y,mem_sdiff.mpr ⟨hy,n⟩⟩
  have hb : u ∈ unabsorbed (q.indexed H) J (q.terminals J) :=
    mem_filter.mpr ⟨small (cluster_self _ hu),small⟩
  rw [q.unabsorbed_eq hj hh Subset.rfl] at hb
  exact ni (mem_inter.mp hb).1

theorem all_pairs_of_tight (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (tight : (q.terminals J).card = (q.isolates J).card + 2*(q.heavyClasses H J).card)
    (three : 3 ≤ (q.terminals J).card) (hc : K ∈ q.heavyClasses H J) :
    q.LocalPair H J K := by
  have := q.class_pairs_count hj hh
  have eq := eq_of_subset_of_card_le (show q.pairClasses H J ⊆ q.heavyClasses H J from
    filter_subset _ _) (by omega)
  exact ⟨hj,hh,eq.symm ▸ hc,three⟩

theorem tight_large_or_leaf (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (tight : (q.terminals J).card = (q.isolates J).card + 2*(q.heavyClasses H J).card)
    (three : 3 ≤ (q.terminals J).card) (hp : p ∈ q.terminals J) :
    3 ≤ (usable R.graph J p).card ∨ q.valence H p ≤ 1 := by
  by_cases mark : p ∈ q.largeEnds J
  · exact .inl (mem_filter.mp mark).2
  right
  refine (card_le_card (q.linksAt_mono hh.sub p)).trans ?_
  change q.valence (q.heavyPool J) p ≤ 1
  by_cases iso : p ∈ q.isolates J
  · rw [isolated_valence_zero hj.1 iso]; decide
  have pj := (mem_sdiff.mp hp).1
  have pair := all_pairs_of_tight hj hh tight three (cluster_is_heavy hj.1 hh pj iso)
  obtain ⟨r,hr⟩ := card_pos.mp (pair.direct_pos (mem_inter.mpr ⟨cluster_self _ pj,hp⟩))
  obtain ⟨e,rt⟩ := mem_inter.mp hr
  exact small_valence_bound hj.1 hp mark rt (mem_usable.mp (usable_symm pj e)).2

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree)

include A in
theorem pair_joint (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (three : 3 ≤ (q.terminals J).card)
    (tight : (q.terminals J).card = (q.isolates J).card + 2*(q.heavyClasses (B.heavy J) J).card) :
    P.failures J + P.terminalCount J ≤ q.cycles J +
      4*((q.heavyClasses (B.heavy J) J).card - 1) + 2*(q.isolates J).card := by
  have hh := B.basis _ (mem_filter.mp hj.1).1
  have := P.all_terminal_joint A hx hq hj (fun _ hp => tight_large_or_leaf hj hh tight three hp)
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.pair_joint
