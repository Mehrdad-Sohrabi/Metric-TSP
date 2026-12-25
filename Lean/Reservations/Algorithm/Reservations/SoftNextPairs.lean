import Reservations.SoftNextProfile

/-! # Structure of the remaining blocks with no isolated terminals -/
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

structure PairBlock (q : Schedule R R.children) (H : Labels q.final.card) (J : Finset (Piece n)) : Prop where
  rel : q.relevant J
  hh : q.First H J
  zero : (q.isolates J).card = 0
  many : 4 ≤ (q.terminals J).card
  pairs : (q.terminals J).card = 2*(q.heavyClasses H J).card

namespace PairBlock
variable (g : q.PairBlock H J)
include g

theorem all_classes : q.heavyClasses H J = clusters (q.indexed H) J := by
  have := q.component_count g.rel.1 g.hh.1
  have := g.zero
  exact eq_of_subset_of_card_le (filter_subset _ _) (by omega)

theorem at_point (hu : u ∈ J) : cluster (q.indexed H) J u ∈ q.heavyClasses H J := by
  rw [g.all_classes]
  exact mem_image_of_mem _ hu

theorem all_pairs : q.pairClasses H J = q.heavyClasses H J := by
  have := q.class_pairs_count g.rel g.hh.1
  have := g.pairs
  exact eq_of_subset_of_card_le (filter_subset _ _) (by omega)

theorem local_pair (hc : K ∈ q.heavyClasses H J) : q.LocalPair H J K :=
  ⟨g.rel,g.hh.1,by rw [g.all_pairs];exact hc,(by decide : 3 ≤ 4).trans g.many⟩

theorem positive (hu : u ∈ J) : 1 ≤ q.valence H u := by
  let C := cluster (q.indexed H) J u
  have hc := (g.local_pair (g.at_point hu)).comp
  have two := (q.heavy_class_two g.rel g.hh.1 (g.at_point hu)).trans
    (card_le_card (show C ∩ q.terminals J ⊆ C from inter_subset_left))
  have sub : ({u} : Finset _) ⊂ C :=
    ⟨singleton_subset_iff.mpr (cluster_self _ hu),fun h => by
      have := two.trans (card_le_card h)
      rw [card_singleton] at this
      omega⟩
  obtain ⟨v,hv,w,hw,E,_⟩ := cross_of_connected (component_connected hc) sub (singleton_nonempty _)
  rw [mem_singleton] at hv
  rw [← hv,q.neighbor_valence (g.hh.1.sub.trans inter_subset_right)]
  exact card_pos.mpr ⟨w,mem_filter.mpr ⟨component_sub hc hw,E⟩⟩

theorem terminal_degrees (t : Forest T (q.blockEdges J)) (keep : H ⊆ T) (hz : q.cycles J = 0) :
    ∀ u ∈ q.terminals J, q.valence H u = 1 := by
  have hp := g.pairs
  have ht := q.terminal_sub J
  have sub : H ⊆ q.blockEdges J := g.hh.1.sub.trans inter_subset_right
  have hJ := q.valence_sum sub
  rw [← sum_inter_add_sum_sdiff _ q.ordinary,← terminals] at hJ
  have ho := q.heavy_incidence g.hh.1
  have hs := q.inside_count g.rel.1 g.hh
  have hc := q.cycles_eq g.rel g.hh.1
  rw [q.pool_count g.rel] at hc
  have he := q.component_count g.rel.1 g.hh.1
  have h₀ := g.zero
  have hi := q.completion_count g.rel.1 g.hh.1 t keep
  have hq := q.rank_excess g.rel g.hh.1 t keep
  have hsum : (∑ u ∈ q.terminals J, q.valence H u) = (q.terminals J).card := by omega
  intro u hu
  have hn := g.positive (ht hu)
  by_contra! neq
  have hh := sum_lt_sum (s:=q.terminals J) (f:=fun _ => (1:ℕ)) (g:=q.valence H)
    (fun _ hv => g.positive (ht hv)) ⟨u,hu,by omega⟩
  rw [sum_const,smul_eq_mul,mul_one,hsum] at hh
  exact lt_irrefl _ hh

end PairBlock
end Reservations.Bands.Region.Schedule
