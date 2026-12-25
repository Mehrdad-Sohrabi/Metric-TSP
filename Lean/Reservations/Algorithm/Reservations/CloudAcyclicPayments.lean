import Reservations.CloudAcyclicSides

/-! # A strict three-per-component bound in the terminal graph

A counted vertex has at least two terminal neighbors. An uncounted
vertex in a nontrivial heavy component supplies two units on its own.
An isolated exit can use two counted vertices which cannot serve
another exit. Thus the minimum of three units per component improves
by at least one in a component with an uncounted terminal. -/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure
set_option maxHeartbeats 2500000

variable {V : Type*} [DecidableEq V] {G A : SimpleGraph V}
  {J U W I C D : Finset V} {X Y : V}

/-- The graph facts needed of a layer with no excess rank. -/
structure ExitLayer (G A : SimpleGraph V) (J W U I : Finset V) : Prop where
  bic : Biconnected G J
  keep : Retains G A J U
  sub : U ⊆ W
  term : W ⊆ J
  live : (J \ W).Nonempty
  many : 3 ≤ U.card
  counted : ∀ v ∈ W \ U, 2 ≤ (W.filter (G.Adj v)).card
  two : ∀ x ∈ taken A J U, ∃ y, x ≠ y ∧ cluster A J x ∩ U = {x,y}
  leaf : ∀ x ∈ taken A J U, x ∉ I →
    (∀ v ∈ J, G.Adj x v → v ∈ W) ∧ ∃ u ∈ cluster A J x,
      u ∉ W ∧ (J.filter (G.Adj u)).card = 2 ∧ ¬connectedOn G ((J.erase u).erase x)

namespace ExitLayer
variable (g : ExitLayer G A J W U I)
include g

theorem counted_payment (hc : D ∈ clusters G W) (miss : ¬ (D ∩ U).Nonempty) :
    3 ≤ (D \ U).card + 2*(D ∩ I).card := by
  have all : D ⊆ D \ U :=
    fun v hv => mem_sdiff.mpr ⟨hv,fun vu => miss ⟨v,mem_inter.mpr ⟨hv,vu⟩⟩⟩
  obtain ⟨v,hv⟩ := component_nonempty hc
  have low := g.counted v (mem_sdiff.mpr ⟨component_sub hc hv,(mem_sdiff.mp (all hv)).2⟩)
  have inc : W.filter (G.Adj v) ⊆ D.erase v := by
    intro z hz
    obtain ⟨zw,vz⟩ := mem_filter.mp hz
    exact mem_erase.mpr ⟨vz.ne.symm,component_adj hc hv zw vz⟩
  have := card_le_card inc
  have := card_le_card all
  have := card_erase_add_one hv
  omega

theorem exit_payment (hc : D ∈ clusters G W) (hX : X ∈ D ∩ taken A J U) (xi : X ∉ I) :
    ∃ P : Finset V, P ⊆ exitClaim G W U D X ∧ P.card = 2 ∧
      ∀ v ∈ P, G.Adj v X ∨ (∃ p ∈ W \ U, G.Adj v p ∧ G.Adj p X) := by
  obtain ⟨xd,xt⟩ := mem_inter.mp hX
  obtain ⟨Y,xy,pair⟩ := g.two X xt
  obtain ⟨iso,u,uc,uw,deg,sep⟩ := g.leaf X xt xi
  exact isolated_claim g.bic g.keep g.sub g.term (mem_image_of_mem _ (g.term (component_sub hc xd)))
    xy pair uc uw deg iso sep g.counted hc xd

theorem pair_payment (hc : D ∈ clusters G W) (hit : (D ∩ U).Nonempty) :
    4 ≤ (D \ U).card + 2*(D ∩ I).card := by
  obtain ⟨X,hX,Y,hY,xy⟩ := terminal_exit_pair g.bic g.keep g.sub g.term g.live g.many g.two hc hit
  have enough (z) (hz : z ∈ D ∩ taken A J U) (zi : z ∉ I) : 2 ≤ (D \ U).card := by
    obtain ⟨P,sub,card,_⟩ := g.exit_payment hc hz zi
    exact card.symm.le.trans (card_le_card (sub.trans (filter_subset _ _)))
  by_cases xi : X ∈ I
  · have x : X ∈ D ∩ I := mem_inter.mpr ⟨(mem_inter.mp hX).1,xi⟩
    by_cases yi : Y ∈ I
    · have y : Y ∈ D ∩ I := mem_inter.mpr ⟨(mem_inter.mp hY).1,yi⟩
      have := one_lt_card.mpr ⟨X,x,Y,y,xy⟩
      omega
    have := card_pos.mpr (show (D ∩ I).Nonempty from ⟨X,x⟩)
    have := enough Y hY yi
    omega
  by_cases yi : Y ∈ I
  · have := card_pos.mpr (show (D ∩ I).Nonempty from ⟨Y,mem_inter.mpr ⟨(mem_inter.mp hY).1,yi⟩⟩)
    have := enough X hX xi
    omega
  obtain ⟨P,pSub,pCard,_⟩ := g.exit_payment hc hX xi
  obtain ⟨Q,qSub,qCard,qPath⟩ := g.exit_payment hc hY yi
  have dis : Disjoint P Q := by
    refine disjoint_left.mpr fun v vp vq => ?_
    have yu := (mem_sdiff.mp (mem_inter.mp hY).2).1
    exact xy ((mem_filter.mp (pSub vp)).2 Y yu (qPath v vq)).symm
  have ub : P ∪ Q ⊆ D \ U :=
    union_subset (pSub.trans (filter_subset _ _)) (qSub.trans (filter_subset _ _))
  have low := card_le_card ub
  rw [card_union_of_disjoint dis] at low
  omega

theorem terminal_total (iw : I ⊆ W) :
    3*(clusters G W).card + 1 ≤ (W \ U).card + 2*I.card := by
  obtain ⟨x,xu⟩ := card_pos.mp (show 0 < U.card by have := g.many; omega)
  let D := cluster G W x
  have hc : D ∈ clusters G W := mem_image_of_mem _ (g.sub xu)
  have hit : (D ∩ U).Nonempty := ⟨x,mem_inter.mpr ⟨cluster_self _ (g.sub xu),xu⟩⟩
  have each (C) (cc : C ∈ clusters G W) :
      3 + (if C = D then 1 else 0) ≤ (C \ U).card + 2*(C ∩ I).card := by
    by_cases eq : C = D
    · subst C
      rw [ite_eq_left rfl]
      exact g.pair_payment hc hit
    rw [ite_eq_right eq,add_zero]
    by_cases meets : (C ∩ U).Nonempty
    · exact (show 3 ≤ 4 by decide).trans (g.pair_payment cc meets)
    exact g.counted_payment cc meets
  have count (P : Finset V) (ps : P ⊆ W) :
      (∑ C ∈ clusters G W, (C ∩ P).card) = P.card := by
    have dis : (↑(clusters G W) : Set (Finset V)).PairwiseDisjoint (fun C => C ∩ P) := by
      intro C c D d ne
      exact disjoint_left.mpr fun _ hc hd => ne
        ((component_eq c (mem_inter.mp hc).1).trans (component_eq d (mem_inter.mp hd).1).symm)
    have eq : (clusters G W).biUnion (fun C => C ∩ P) = P := by
      ext z
      rw [mem_biUnion]
      refine ⟨fun ⟨C,_,h⟩ => (mem_inter.mp h).2,fun h => ?_⟩
      exact ⟨cluster G W z,mem_image_of_mem _ (ps h),mem_inter.mpr ⟨cluster_self _ (ps h),h⟩⟩
    rw [← card_biUnion dis,eq]
  have sum := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',ite_eq_left hc,
    ← mul_sum,count I iw] at sum
  have split := Finset.sum_congr (s₁:=clusters G W) (s₂:=clusters G W) rfl
    (fun C _ => card_sdiff_add_card_inter C U)
  have full : (∑ C ∈ clusters G W, C.card) = W.card := by
    refine Eq.trans ?_ (count W Subset.rfl)
    exact sum_congr rfl fun C h => by rw [inter_eq_left.mpr (component_sub h)]
  rw [sum_add_distrib,count U g.sub,full] at split
  have := card_sdiff_add_card_eq_card g.sub
  omega

end ExitLayer
end Reservations.Bands.Residual
#print axioms Reservations.Bands.Residual.ExitLayer.terminal_total
