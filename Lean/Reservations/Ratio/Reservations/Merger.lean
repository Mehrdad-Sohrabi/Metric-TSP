import Reservations.LabelLedger

/-!
# Merger certificates with many admissible labels

Growth along a connected graph assembles a binary certificate. Its
universal edge condition lets the two primary directions on the same
link use independent labels. Every single-label transversal also spans
the certified set using only internal edges.
-/
noncomputable section
namespace Reservations.Grid
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 2000000
variable {n : ℕ} {I : Type} {pool : I → Labels n} {U : Piece n}

inductive Merger (pool : I → Labels n) : Piece n → Prop
  | point (u : Fin n) : Merger pool {u}
  | join {A B : Piece n} (i : I) (left : Merger pool A) (right : Merger pool B)
      (sep : Disjoint A B) (all : pool i ⊆ betweenEdges A B) : Merger pool (A ∪ B)

namespace Merger

theorem grow {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (P : V → Piece n) (pos : S.Nonempty)
    (conn : ∀ a ∈ S, ∀ b ∈ S, G.Reachable a b)
    (closed : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S)
    (sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (P a) (P b))
    (initial : ∀ a ∈ S, Merger pool (P a))
    (span : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ i, pool i ⊆ betweenEdges (P a) (P b)) :
    Merger pool (S.biUnion P) := by
  let eligible := S.powerset.filter fun T => T.Nonempty ∧ Merger pool (T.biUnion P)
  obtain ⟨a,ha⟩ := pos
  have hne : eligible.Nonempty := by
    refine ⟨{a},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),
      singleton_nonempty _,?_⟩⟩
    simpa using initial a ha
  obtain ⟨T,hT,hmax⟩ := exists_max_image eligible Finset.card hne
  obtain ⟨hs,⟨u,hu⟩,built⟩ := mem_filter.mp hT
  have sub := mem_powerset.mp hs
  have eq : S ⊆ T := by
    intro v hv
    refine Bands.propagate_reachable (conn u (sub hu) v hv) (· ∈ T) hu ?_
    intro a b ha' he
    by_contra hn
    have hb := closed a (sub ha') b he
    obtain ⟨i,hi⟩ := span a (sub ha') b hb he
    have hd : Disjoint (T.biUnion P) (P b) := by
      refine disjoint_left.mpr fun j hj hk => ?_
      obtain ⟨w,hw,hj⟩ := mem_biUnion.mp hj
      exact disjoint_left.mp (sep w (sub hw) b hb (fun e => hn (e ▸ hw))) hj hk
    have hext : Merger pool ((insert b T).biUnion P) := by
      rw [biUnion_insert,union_comm]
      refine .join i built (initial b hb) hd ?_
      intro e h
      obtain ⟨r,hr,s,hs,rfl⟩ := (mem_filter.mp (hi h)).2
      exact mem_filter.mpr ⟨mem_univ _,r,mem_biUnion.mpr ⟨a,ha',hr⟩,s,hs,rfl⟩
    have give := hmax (insert b T) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hb sub),insert_nonempty _ _,hext⟩)
    rw [card_insert_of_notMem hn] at give
    omega
  rw [Subset.antisymm eq sub]
  exact built

theorem internal [Fintype I] (h : Merger pool U) {f : I → Label n}
    (hf : ∀ i, f i ∈ pool i) :
    ∀ u ∈ U, ∀ v ∈ U, (edgeGraph (univ.image f ∩ insideEdges U)).Reachable u v := by
  induction h with
  | point a =>
    intro u hu v hv
    rw [mem_singleton.mp hu,mem_singleton.mp hv]
  | @join A B i _ _ hd hall left right =>
    let G := edgeGraph (univ.image f ∩ insideEdges (A ∪ B))
    have mono {C : Piece n} (h : C ⊆ A ∪ B) :
        edgeGraph (univ.image f ∩ insideEdges C) ≤ G := by
      refine edgeGraph_mono (inter_subset_inter Subset.rfl ?_)
      intro e he
      exact mem_insideEdges.mpr ⟨(mem_insideEdges.mp he).1,
        fun w hw => h ((mem_insideEdges.mp he).2 w hw)⟩
    obtain ⟨a,ha,b,hb,eq⟩ := (mem_filter.mp (hall (hf i))).2
    have ne : a ≠ b := fun e => disjoint_left.mp hd (e ▸ ha) hb
    have hab : G.Adj a b := by
      refine edgeGraph_adj.mpr ⟨mem_inter.mpr ⟨?_,mem_insideEdges.mpr
        ⟨mt Sym2.mk_isDiag_iff.mp ne,?_⟩⟩,ne⟩
      · exact mem_image.mpr ⟨i,mem_univ _,eq⟩
      intro w hw
      rcases Sym2.mem_iff.mp hw with rfl|rfl
      · exact mem_union_left _ ha
      exact mem_union_right _ hb
    have to_a (v) (hv : v ∈ A ∪ B) : G.Reachable v a := by
      rcases mem_union.mp hv with h|h
      · exact (left v h a ha).mono (mono subset_union_left)
      exact ((right v h b hb).mono (mono subset_union_right)).trans hab.symm.reachable
    exact fun u hu v hv => (to_a u hu).trans (to_a v hv).symm

theorem transversal [Fintype I] (h : Merger pool (univ : Piece n)) (hn : 1 ≤ n)
    (size : Fintype.card I + 1 = n) {f : I → Label n}
    (hf : ∀ i, f i ∈ pool i) (off : ∀ i, ¬(f i).IsDiag) :
    IsSpanningTree n (univ.image f) ∧ Function.Injective f := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let T := univ.image f
  have hs : T ⊆ edgeFinset n := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨mem_univ _,off i⟩
  have hc : (edgeGraph T).Connected :=
    ⟨fun u v => (h.internal hf u (mem_univ _) v (mem_univ _)).mono
      (edgeGraph_mono inter_subset_left)⟩
  have he := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,
    edgeFinset_edgeGraph hs,Fintype.card_fin] at he
  have hle : T.card ≤ Fintype.card I := card_image_le.trans_eq card_univ
  have hcard : T.card = Fintype.card I := by omega
  exact ⟨⟨fun _ he => (mem_filter.mp (hs he)).2,by change T.card = _; omega,hc⟩,
    fun i j e => (card_image_iff.mp (hcard.trans card_univ.symm)) (mem_univ i) (mem_univ j) e⟩

end Merger
end Reservations.Grid
