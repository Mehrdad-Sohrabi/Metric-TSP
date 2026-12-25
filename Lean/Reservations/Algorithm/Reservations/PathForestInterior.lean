import Reservations.PathCoreTests
import Reservations.ChildEmbedding

/-!
# Deriving the test hypotheses from forest edges

A vertex is full when its two core edges are precisely its edges in
the tree, locally within the block. Between full vertices at least one
test is possible. A full vertex can also test towards a leaf.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 1800000
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
    {B J W : Finset V} {u v w p q s t : V}

def FullAt (G H : SimpleGraph V) (J : Finset V) (w : V) : Prop :=
  w ∈ J ∧ (usable G J w).card = 2 ∧
    ∀ v ∈ J, H.Adj w v ↔ v ∈ usable G J w

def LeafAt (H : SimpleGraph V) (J : Finset V) (u w : V) :=
  ∀ v ∈ J, H.Adj u v → v = w

theorem forest_split (ha : H.IsAcyclic) (hw : H.Adj w p) (hv : H.Adj w q)
    (ne : p ≠ q) : ¬(remaining H (J.erase w)).Reachable p q := by
  intro h
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ha hw)
  have sub : remaining H (J.erase w) ≤ H.deleteEdges {s(w,p)} := by
    intro a b he
    refine deleteEdges_adj.mpr ⟨he.1,?_⟩
    intro eq
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with h|h
    · exact (mem_erase.mp he.2.1).1 h.1
    exact (mem_erase.mp he.2.2).1 h.2
  have edge : (H.deleteEdges {s(w,p)}).Adj w q := by
    refine deleteEdges_adj.mpr ⟨hv,?_⟩
    intro eq
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with h|h
    · exact ne h.2.symm
    exact hw.ne h.1
  exact edge.reachable.trans (h.symm.mono sub)

theorem FullAt.has_other (hw : FullAt G H J w) (ha : H.IsAcyclic) (hp : p ∈ J)
    (he : H.Adj w p) : ∃ q, Interior G H J w p q ∧ H.Adj w q := by
  have hm := (hw.2.2 _ hp).mp he
  obtain ⟨r,t,hrt,eq⟩ := card_eq_two.mp hw.2.1
  have ex : ∃ q, usable G J w = {p,q} ∧ p ≠ q := by
    rw [eq,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact ⟨_,eq,hrt⟩
    exact ⟨_,eq.trans (pair_comm _ _),hrt.symm⟩
  obtain ⟨q,hq,ne⟩ := ex
  have hs : q ∈ usable G J w := by rw [hq]; simp
  have adj := (hw.2.2 _ (mem_usable.mp hs).1).mpr hs
  refine ⟨q,⟨hw.1,hq,ne,?_,forest_split ha he adj ne⟩,adj⟩
  intro v hv e
  simpa only [hq,mem_insert,mem_singleton] using (hw.2.2 _ hv).mp e

theorem Interior.leaf (a : Interior G H J w p q) (hc : connectedOn H J)
    (hp : LeafAt H J p w) : Testable G H J w p q := by
  intro v hv he hn
  refine (a.either hc (mem_erase.mpr ⟨he.ne.symm,hv⟩)).resolve_left ?_
  intro hr
  obtain ⟨z,hz,e,_⟩ := neighbor_of_reachable H (J.erase w)
    (mem_erase.mpr ⟨hn,mem_erase.mpr ⟨he.ne.symm,hv⟩⟩) hr.symm
  obtain ⟨hne,hm⟩ := mem_erase.mp (mem_erase.mp hz).2
  exact hne (hp _ hm e)

theorem FullAt.test_pair (hw : FullAt G H J w) (hp : FullAt G H J p)
    (hb : Biconnected G J) (le : H ≤ G) (hc : connectedOn H J) (ha : H.IsAcyclic)
    (he : H.Adj w p) :
    (∃ q, Interior G H J w p q ∧ Testable G H J w p q) ∨
    (∃ q, Interior G H J p w q ∧ Testable G H J p w q) := by
  obtain ⟨q,a,_⟩ := hw.has_other ha hp.1 he
  obtain ⟨r,b,_⟩ := hp.has_other ha hw.1 he.symm
  exact (a.test_or b hb le hc).imp (fun h => ⟨_,a,h⟩) (fun h => ⟨_,b,h⟩)

theorem Interior.both (a : Interior G H J w p q)
    (h₁ : Testable G H J w p q) (h₂ : Testable G H J w q p) :
    ∀ v ∈ J, G.Adj w v → v = p ∨ v = q := by
  intro v hv he
  refine or_iff_not_imp_left.mpr fun hp => ?_
  by_contra hq
  exact a.separated ((h₂ v hv he hq).trans (h₁ v hv he hp).symm)

end Reservations.Bands.Residual
