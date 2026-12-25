import Reservations.PathTriadBridge

/-!
# The direction of a single failed edge
Choose the contact as owner if ordinary. The opposite branch then
contains no chord from the owner, by the test at the opposite end.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

structure Lone (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) (C W U X : Piece n) : Prop where
  L : q.SingleLink H T J C W
  owner : U ∈ J ∩ q.ordinary
  failed : ∃ e, H \ q.trialEdges T J = {e} ∧ Sym2.map q.U e = s(U,X)
  contact : C = U ∨ X ∈ q.terminals J
  adj : (q.indexed H).Adj U X

theorem SingleLink.lone (L : q.SingleLink H T J C W)
    (h : (H \ q.trialEdges T J).card = 1) :
    ∃ U X, q.Lone H T J C W U X := by
  obtain ⟨e,he⟩ := card_eq_one.mp h
  have hs := L.failures_sub (show e ∈ H \ q.trialEdges T J from he.symm ▸ mem_singleton_self _)
  obtain ⟨V,hv,ha,heq⟩ := q.linksAt_other (L.base.sub.trans inter_subset_right) hs
  by_cases ho : C ∈ q.ordinary
  · exact ⟨C,V,L,mem_inter.mpr ⟨L.hu,ho⟩,⟨e,he,heq⟩,.inl rfl,ha⟩
  exact ⟨V,C,L,mem_inter.mpr ⟨hv,(q.basis_touches L.base ha).resolve_left ho⟩,
    ⟨e,he,heq.trans Sym2.eq_swap⟩,.inr (mem_sdiff.mpr ⟨L.hu,ho⟩),ha.symm⟩

namespace Lone
variable (b : q.Lone H T J C W U X)
include b

theorem usable_link : X ∈ usable R.graph J U :=
  q.basis_core b.L.triad.rel.1 b.L.base b.adj

theorem isolate : W ∈ q.terminals J := (mem_filter.mp b.L.iso).1
theorem x_ne : X ≠ W := by
  rintro rfl
  exact q.isolate_no_heavy b.L.triad.rel.1 b.L.base b.L.iso b.adj.symm

theorem no_trial {e} (_he : e ∈ H) (heq : Sym2.map q.U e = s(X,U)) :
    e ∉ q.trialEdges T J := by
  obtain ⟨f,hf,hg⟩ := b.failed
  have eq : e = f := Sym2.map.injective q.U_inj (heq.trans (Sym2.eq_swap.trans hg.symm))
  exact (mem_sdiff.mp (show e ∈ H \ q.trialEdges T J from by rw [hf,eq]; simp)).2

theorem outside (hC : C = U) (hz : Z ∈ q.neighbors U) (hne : Z ≠ X) :
    Z ∉ cluster (q.indexed H) (J.erase U) X := by
  subst C
  intro hm
  obtain ⟨hz',hr⟩ := mem_cluster.mp hm
  obtain ⟨Y,hy,hxy,hr'⟩ := neighbor_of_reachable (q.indexed H) (J.erase U)
    (mem_erase.mpr ⟨hne,hz'⟩) hr.symm
  have hj := b.L.triad.rel.1
  have hm₀ := q.indexed_mono b.L.keeps
  have hn := (mem_erase.mp (mem_erase.mp hy).2).1
  have h₀ := (mem_erase.mp (mem_erase.mp hy).2).2
  have hX := (mem_usable.mp b.usable_link).1
  have hU := (mem_inter.mp b.owner).1
  obtain ⟨i,j,rfl,rfl,ha⟩ := b.adj.symm
  have he' := (edgeGraph_adj.mp ha).1
  have hf : s(i,j) ∉ q.flags H T (q.U i) :=
    fun h => (q.indexed_adj.mpr ha).ne (b.L.only_flag hX h)
  rcases q.flag_alternative hj b.L.base b.L.tree b.L.keeps he' hf with h|h
  · obtain ⟨P,a,_⟩ := h.2.has_other (q.indexed_forest b.L.tree.acyclic) hU
      (hm₀ (q.indexed_adj.mpr ha))
    have eq : Y = P := (a.limited _ h₀ (hm₀ hxy)).resolve_left hn
    subst Y
    have ht' : ¬ Testable R.graph (q.indexed T) J (q.U i) (q.U j) P :=
      fun h' => b.no_trial he' rfl (mem_filter.mpr ⟨b.L.keeps he',_,_,
        q.options_mem.mpr ⟨hU,h.1,P,a,h'⟩,rfl⟩)
    exact a.exclusion (mem_filter.mp hj).2
      (q.indexed_le (b.L.tree.sub.trans (q.block_sub J)))
      (q.block_spanning (mem_filter.mp hj).1 b.L.tree) ht' (mem_erase.mpr ⟨hne,(mem_erase.mp hz').2⟩)
      (q.neighbors_mem hz).2
      (hr'.symm.mono ((remaining_le hm₀ _).trans
        (remaining_mono _ (erase_subset_erase _ (erase_subset _ _)))))
  exact hn (h _ h₀ (hm₀ hxy))

theorem core_sub (hv : V ∈ J) (hy : Y ∈ J) (hw : V ≠ W) (hw' : Y ≠ W)
    (ha : (core R.graph J).Adj V Y) : (q.indexed H).Adj V Y := by
  rw [b.L.full_basis]
  by_cases ho : V ∈ q.ordinary
  · exact q.ordinary_link b.L.triad.rel.1 hv ho (mem_usable.mpr ⟨hy,ha⟩)
  by_cases ho' : Y ∈ q.ordinary
  · exact (q.ordinary_link b.L.triad.rel.1 hy ho' (mem_usable.mpr ⟨hv,ha.symm⟩)).symm
  have pole (Z) (hz : Z ∈ J) (ho : Z ∉ q.ordinary) (hw : Z ≠ W) : Z ∈ q.poles J :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hz,ho⟩,fun hi =>
      hw (card_le_one.mp b.L.triad.one.le _ hi _ b.L.iso)⟩
  exact (b.L.triad.no_core_poles (pole V hv ho hw) (pole Y hy ho' hw')
    (mem_usable.mpr ⟨hy,ha⟩)).elim

theorem x_bypass (hz : Z ∈ q.neighbors U) (hne : Z ≠ X) (hw : Z ≠ W) :
    (remaining R.graph ((J.erase U).erase Z)).Reachable X W := by
  have hj := b.L.triad.rel.1
  have hU := mem_inter.mp b.owner
  have hX := mem_erase.mpr ⟨b.adj.ne.symm,(mem_usable.mp b.usable_link).1⟩
  have hW := mem_erase.mpr ⟨(show W ≠ U from fun h => (mem_sdiff.mp b.isolate).2
    (h.symm ▸ hU.2)),(mem_sdiff.mp b.isolate).1⟩
  let M := remaining R.graph ((J.erase U).erase Z)
  rcases b.contact with hC|ht
  · let D := cluster (q.indexed H) (J.erase U) X
    have hd : X ∈ D := cluster_self _ hX
    have sub : D ⊆ (J.erase U).erase Z := fun V hv => mem_erase.mpr
      ⟨fun eq => b.outside hC hz hne (eq ▸ hv),(mem_cluster.mp hv).1⟩
    have hr := (mem_filter.mp hj).2.core_biconnected.erase _ hU.1 _ hX _ hW
    have h : W ∈ D ∧ W ≠ W ∨ M.Reachable X W := by
      refine propagate_reachable hr (fun V => V ∈ D ∧ V ≠ W ∨ M.Reachable X W)
        (.inl ⟨hd,b.x_ne⟩) ?_
      intro V Y hv he
      rcases hv with ⟨hv,hv'⟩|h
      · by_cases hy : Y = W
        · subst Y
          have hr' := cluster_connected (q.indexed H) hX X hd V hv
          have hle := q.indexed_le ((b.L.base.sub.trans inter_subset_right).trans (q.block_sub _))
          have hxy : M.Adj V W := ⟨he.1.1,sub hv,mem_erase.mpr ⟨hw.symm,hW⟩⟩
          exact .inr ((hr'.mono ((remaining_le hle _).trans (remaining_mono _ sub))).trans hxy.reachable)
        have ha := b.core_sub (mem_erase.mp he.2.1).2 (mem_erase.mp he.2.2).2 hv' hy he.1
        exact .inl ⟨mem_cluster.mpr ⟨he.2.2,(mem_cluster.mp hv).2.trans
          (Adj.reachable (show (remaining (q.indexed H) (J.erase U)).Adj V Y from
            ⟨ha,he.2.1,he.2.2⟩))⟩,hy⟩
      exact .inr h
    exact h.resolve_left (fun hh => hh.2 rfl)
  have hp : X ∈ q.poles J := mem_sdiff.mpr ⟨ht,fun hi =>
    b.x_ne (card_le_one.mp b.L.triad.one.le _ hi _ b.L.iso)⟩
  have hxw : X ∈ usable R.graph J W := by rw [b.L.triad.degree b.L.iso]; exact hp
  exact Adj.reachable (show M.Adj X W from ⟨(mem_usable.mp hxw).2.1.symm,
    mem_erase.mpr ⟨hne.symm,hX⟩,mem_erase.mpr ⟨hw.symm,hW⟩⟩)

end Lone
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Lone.x_bypass
