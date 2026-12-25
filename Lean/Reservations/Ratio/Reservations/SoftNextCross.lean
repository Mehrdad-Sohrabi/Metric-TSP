import Reservations.SoftNextCut

/-! # Applying separation to the completion tree -/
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

namespace FlatBlock
variable (g : q.FlatBlock H T J)
include g

theorem class_term_contact (hK : K ∈ q.heavyClasses H J)
    (clean : ∀ a ∈ K, a ∈ q.ordinary → ∀ b ∈ J, b ∈ q.ordinary → R.graph.Adj a b → b ∈ K) :
    1 ≤ ∑ e ∈ T \ H, q.touchesIn (q.terminals J) e := by
  have k := g.local_pair hK
  have hs : K ⊂ J := by
    obtain ⟨u,hu⟩ := k.outer_end
    exact ⟨component_sub k.comp,fun bad => (mem_sdiff.mp hu).2
      (bad (q.terminal_sub J (mem_sdiff.mp hu).1))⟩
  obtain ⟨u,hu,v,hv,E,vk⟩ := cross_of_connected
    (q.block_spanning (mem_filter.mp g.rel.1).1 g.t) hs (component_nonempty k.comp)
  have term : u ∈ q.terminals J ∨ v ∈ q.terminals J := by
    by_cases ho : u ∈ q.ordinary
    · right
      exact mem_sdiff.mpr ⟨hv,fun vo => vk (clean u hu ho v hv vo
        (q.indexed_le (g.t.sub.trans (q.block_sub _)) E))⟩
    exact .inl (mem_sdiff.mpr ⟨component_sub k.comp hu,ho⟩)
  obtain ⟨i,j,rfl,rfl,adj⟩ := E
  have he : s(i,j) ∈ T \ H := mem_sdiff.mpr ⟨(edgeGraph_adj.mp adj).1,fun e =>
    vk (component_adj k.comp hu hv (q.adj_of_mem
      (g.hh.1.sub.trans (inter_subset_right.trans (q.block_sub J))) e))⟩
  refine le_trans ?_ (single_le_sum (s:=T \ H) (f:=q.touchesIn (q.terminals J))
    (fun _ _ => Nat.zero_le _) he)
  rw [q.touches_pair (fun e => adj.ne (q.U_inj e))]
  rcases term with h|h <;> rw [ite_eq_left h] <;> omega

theorem cross_restriction (three : 3 ≤ (q.heavyClasses H J).card)
    {i j : Fin q.final.card} (he : s(i,j) ∈ T \ H)
    (small : q.touchesIn (q.terminals J) s(i,j) < 1) :
    7 ≤ (q.terminals J).card ∧ (H \ q.trialEdges T J).card < 2*((q.terminals J).card-2) := by
  obtain ⟨hF,hi,hj⟩ := q.block_mem.mp (g.t.sub (mem_sdiff.mp he).1)
  have edge := q.mem_F.mp hF
  rw [q.touches_pair edge.ne] at small
  have io : q.U i ∈ q.ordinary := by
    by_contra hn
    rw [ite_eq_left (show q.U i ∈ q.terminals J from mem_sdiff.mpr ⟨hi,hn⟩)] at small
    omega
  have jo : q.U j ∈ q.ordinary := by
    by_contra hn
    rw [ite_eq_left (show q.U j ∈ q.terminals J from mem_sdiff.mpr ⟨hj,hn⟩)] at small
    omega
  let K := cluster (q.indexed H) J (q.U i)
  let M := cluster (q.indexed H) J (q.U j)
  have km : K ≠ M := fun eq => g.outside_link g.t g.keep he
    (show q.U j ∈ K from eq.symm ▸ (show q.U j ∈ M from cluster_self _ hj))
  have left : (q.heavyClasses H J \ {K,M}).Nonempty := by
    have sub := card_le_card (show q.heavyClasses H J ∩ {K,M} ⊆ {K,M} from inter_subset_right)
    rw [card_pair km] at sub
    have := card_sdiff_add_card_inter (q.heavyClasses H J) {K,M}
    exact card_pos.mp (by omega)
  obtain ⟨W,hW⟩ := left
  obtain ⟨hW,nW⟩ := mem_sdiff.mp hW
  rw [mem_insert,mem_singleton] at nW
  obtain ⟨h₁,h₂⟩ := g.third_side (g.at_point hi) (g.at_point hj) hW km
    (fun e => nW (.inl e.symm)) (fun e => nW (.inr e.symm))
    (cluster_self _ hi) io (cluster_self _ hj) jo edge
  have h₃ := g.class_term_contact hW h₂
  have h₄ := g.miss_plus_incidence g.t g.keep
  have := g.hz
  exact ⟨h₁,by omega⟩

theorem missed (three : 3 ≤ (q.heavyClasses H J).card) :
    (H \ q.trialEdges T J).card ≤ 3*((q.heavyClasses H J).card-1) ∨
    (7 ≤ (q.terminals J).card ∧ (H \ q.trialEdges T J).card < 2*((q.terminals J).card-2)) := by
  by_cases all : ∀ e ∈ T \ H, 1 ≤ q.touchesIn (q.terminals J) e
  · left
    have := g.miss_if_terminal g.t g.keep all
    simpa only [g.hz,mul_zero,add_zero] using this
  push Not at all
  obtain ⟨e,he,small⟩ := all
  induction e using Sym2.ind with
  | _ i j => exact .inr (g.cross_restriction three he small)

end FlatBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.FlatBlock.missed
