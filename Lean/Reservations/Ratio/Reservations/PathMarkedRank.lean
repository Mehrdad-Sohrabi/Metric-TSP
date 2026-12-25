import Reservations.PathInnerBridges

/-!
# Rank bounds when every terminal has a mark
Deleting the excess heavy edges leaves a connected block after the
direct edges of height zero are retained. Before deletion, the number
of links is limited by the degrees two and three in the core.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 3100000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V : Piece n}
  {H : Labels q.final.card} {S : q.PriceSeed} {B : q.BlockTrees}

theorem direct_disjoint (hh : Forest H (q.heavyPool J)) (o : q.Orientation H J) :
    Disjoint (q.heavyPool J) (o.edges 0) := by
  refine disjoint_left.mpr fun e he hd => ?_
  have hn := (mem_filter.mp (mem_filter.mp hd).1).2.1
  induction e using Sym2.ind with
  | _ i j =>
    apply hn
    change (edgeGraph H).Reachable i j
    rw [hh.reach]
    have hf : s(i,j) ∈ q.F := q.block_sub J (mem_inter.mp he).2
    exact (edgeGraph_adj.mpr ⟨he,fun h => (q.mem_F.mp hf).ne (congrArg q.U h)⟩).reachable

theorem direct_core (o : q.Orientation H J) (he : (q.indexed (o.edges 0)).Adj U V) :
    V ∈ usable R.graph J U := by
  obtain ⟨i,j,rfl,rfl,h⟩ := he
  obtain ⟨hd,_⟩ := mem_filter.mp (edgeGraph_adj.mp h).1
  obtain ⟨hu,hv,_,he,_⟩ := o.valid _ hd
  change s(q.U i,q.U j) = s(_,_) at he
  rcases Sym2.eq_iff.mp he with h|h
  · rw [h.1,h.2]
    exact hv
  rw [h.1,h.2]
  exact usable_symm (mem_filter.mp hu).1 hv

theorem marked_degree_count (hj : J ∈ q.cyclic) (o : q.Orientation H J)
    (hm : q.terminals J ⊆ q.marked J) :
    2*(q.heavyPool J ∪ o.edges 0).card ≤ 2*J.card + (q.terminals J).card := by
  let L := q.heavyPool J ∪ o.edges 0
  have hs : L ⊆ q.blockEdges J := union_subset inter_subset_right (o.edge_sub _)
  have h (U) : q.valence L U ≤ (usable R.graph J U).card := by
    rw [q.neighbor_valence hs]
    refine card_le_card fun V hv => ?_
    rcases q.indexed_union (mem_filter.mp hv).2 with h|h
    · exact q.indexed_pool_core hj h
    exact direct_core o h
  have h₁ : (∑ U ∈ J ∩ q.ordinary, q.valence L U) ≤ 2*(J ∩ q.ordinary).card := by
    have t := sum_le_sum (s:=J ∩ q.ordinary) (fun U hu =>
      (h U).trans_eq (q.ordinary_degree (mem_filter.mp hj).1 (mem_inter.mp hu).1 (mem_inter.mp hu).2))
    simpa only [sum_const,smul_eq_mul,mul_comm] using t
  have h₂ : (∑ U ∈ q.terminals J, q.valence L U) ≤ 3*(q.terminals J).card := by
    have t := sum_le_sum (s:=q.terminals J) (fun U hu =>
      (h U).trans_eq (mem_filter.mp (hm hu)).2.2.2.1)
    simpa only [sum_const,smul_eq_mul,mul_comm] using t
  have h₃ := q.valence_sum hs
  rw [← sum_inter_add_sum_sdiff _ q.ordinary,← terminals] at h₃
  have h₄ : (q.terminals J).card + (J ∩ q.ordinary).card = J.card :=
    card_sdiff_add_card_inter ..
  change 2*L.card ≤ _
  omega

theorem marked_rank (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hm : q.terminals J ⊆ q.marked J) : 2*q.cycles J ≤ (q.terminals J).card + 2 := by
  obtain ⟨H,hh⟩ := q.basis J
  obtain ⟨o⟩ := q.orientation H hx hq hj.1
  have hl := q.mark_component_cap hx hq hj.1 hh o ((q.terminal_present hj).mono hm)
  have hm' : (q.marked J).card = (q.terminals J).card :=
    congrArg card (Subset.antisymm (q.mark_terminal_base J) hm)
  rw [hm',Nat.sub_self,max_eq_left (by decide)] at hl
  have hd := marked_degree_count hj.1 o hm
  have hb := (mem_filter.mp hj.1).1
  have hs : H ∪ o.edges 0 ⊆ q.blockEdges J := union_subset
    (hh.sub.trans inter_subset_right) (o.edge_sub 0)
  have hf := hs.trans ((q.block_sub _).trans q.F_sub)
  obtain ⟨F,h,_⟩ := extend hf (empty_subset _) (by rw [edgeGraph_empty]; exact isAcyclic_bot)
  have hc := card_add_numComp_of_isAcyclic (h.sub.trans hf) h.acyclic
  rw [numComp_eq_of_reachable_eq h.reach,q.local_numComp (q.blocks.sub J hb) hs] at hc
  have hi := card_sdiff_add_card_eq_card (q.blocks.sub J hb)
  have he := direct_disjoint hh o
  rw [card_union_of_disjoint he] at hd
  have hF := (card_le_card h.sub).trans (card_union_le H (o.edges 0))
  have hi' := q.cycles_eq hj hh
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.marked_rank
