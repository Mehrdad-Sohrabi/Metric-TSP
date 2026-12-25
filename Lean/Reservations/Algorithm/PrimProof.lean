import PrimCode
import PrimExchange
import MetricTSP.Prelim.Polyhedral

/-!
# Correctness of the deterministic minimum spanning tree

The invariant records exactly the selected vertices, the selected edges
and their machine representation. The exchange property quantifies over
all connected spanning graphs, so we never need to choose an optimum.
-/

namespace Reservations.Prim
open MetricTSP Finset SimpleGraph

variable {n : ℕ} {c : Fin n → Fin n → ℕ}

structure Progress (c : Fin n → Fin n → ℕ) (r : Fin n) (k : ℕ) (es : Edges)
    (S : Vertices n) (F : Links n) : Prop where
  root : r ∈ S
  seen : ∀ i : Fin n, i.val ∈ visited es ↔ i ∈ S
  cardS : S.card = k + 1
  cardF : F.card = k
  offdiag : ∀ e ∈ F, ¬ e.IsDiag
  reach : ∀ i ∈ S, (graph F).Reachable r i
  inside : Internal S F
  safe : Safeguard (symCost c) F
  repr : Represents es F.val
  bounds : ∀ p ∈ es, p.1 < n ∧ p.2 < n

lemma progress_start (c : Fin n → Fin n → ℕ) (hn : 0 < n) :
    Progress c ⟨0,hn⟩ 0 [] {⟨0,hn⟩} ∅ := by
  refine ⟨mem_singleton_self _, ?_, card_singleton _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [visited, Fin.ext_iff]
  · simp
  · intro i hi
    rw [mem_singleton.mp hi]
  · simp [Internal]
  · exact fun T hT => ⟨T,hT,empty_subset _,le_rfl⟩
  · simp [Represents]
  · simp

lemma progress_step (hc : IsMetric c) {r : Fin n} {k : ℕ} {es : Edges}
    {S : Vertices n} {F : Links n} (h : Progress c r k es S F) (hk : k + 1 < n) :
    ∃ S' F', Progress c r (k + 1) (advance (instanceList c) es) S' F' := by
  obtain ⟨u,hu,v,hv,hpick,hmin⟩ :=
    pick_spec c hc h.seen ⟨r,h.root⟩ (by rw [h.cardS]; exact hk)
  have huv : u ≠ v := fun he => hv (he ▸ hu)
  have he : s(u,v) ∉ F := fun hm => hv (h.inside u v hm).2
  have hg : graph F ≤ graph (insert s(u,v) F) := graph_mono (subset_insert _ _)
  rw [advance, hpick]
  refine ⟨insert v S, insert s(u,v) F, mem_insert_of_mem h.root, ?_, ?_, ?_, ?_,
    ?_, ?_, exchange h.inside h.safe hu hv hmin, ?_, ?_⟩
  · intro i
    rw [mem_insert, ← h.seen i, Fin.ext_iff]
    simp [visited, or_left_comm]
  · rw [card_insert_of_notMem hv, h.cardS]
  · rw [card_insert_of_notMem he, h.cardF]
  · intro e hm
    rcases mem_insert.mp hm with rfl | hf
    · exact Sym2.mk_isDiag_iff.not.mpr huv
    · exact h.offdiag e hf
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · have hadj : (graph (insert s(u,i) F)).Adj u i :=
        adj_iff.mpr ⟨mem_insert_self _ _, huv⟩
      exact ((h.reach u hu).mono hg).trans hadj.reachable
    · exact (h.reach i hi).mono hg
  · intro i j hm
    rcases mem_insert.mp hm with hij | hf
    · rcases Sym2.eq_iff.mp hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨mem_insert_of_mem hu, mem_insert_self ..⟩
      · exact ⟨mem_insert_self .., mem_insert_of_mem hu⟩
    · exact ⟨mem_insert_of_mem (h.inside i j hf).1,mem_insert_of_mem (h.inside i j hf).2⟩
  · have hr := h.repr
    unfold Represents at hr ⊢
    rw [insert_val_of_notMem he, Multiset.map_cons, List.map_cons, ← Multiset.cons_coe, hr]
    rfl
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · exact ⟨u.isLt,v.isLt⟩
    · exact h.bounds p hm

lemma progress_iterate (hc : IsMetric c) (hn : 0 < n) (k : ℕ) (hk : k < n) :
    ∃ S F, Progress c ⟨0,hn⟩ k ((advance (instanceList c))^[k] []) S F := by
  induction k with
  | zero => exact ⟨_,_,progress_start c hn⟩
  | succ k ih =>
    obtain ⟨S,F,h⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    exact progress_step hc h hk

structure Result (c : Fin n → Fin n → ℕ) (F : Links n) : Prop where
  repr : Represents (tree (instanceList c)) F.val
  bounds : ∀ p ∈ tree (instanceList c), p.1 < n ∧ p.2 < n
  offdiag : ∀ e ∈ F, ¬ e.IsDiag
  connected : (graph F).Connected
  card : F.card = n - 1
  minimal : ∀ T : Links n, (graph T).Connected →
    ∑ e ∈ F, symCost c e ≤ ∑ e ∈ T, symCost c e

theorem tree_spec (hc : IsMetric c) (hn : 0 < n) : ∃ F, Result c F := by
  obtain ⟨S,F,h⟩ := progress_iterate hc hn (n - 1) (by omega)
  have hfull : S = univ := Finset.eq_univ_of_card S (by
    rw [h.cardS,Fintype.card_fin]; omega)
  refine ⟨F, ?_, ?_, h.offdiag, ?_, h.cardF, ?_⟩
  · rw [tree, cities_correct]
    exact h.repr
  · rw [tree, cities_correct]
    exact h.bounds
  · refine ((graph F).connected_iff_exists_forall_reachable).mpr ⟨⟨0,hn⟩, fun w => h.reach w ?_⟩
    rw [hfull]
    exact mem_univ _
  · intro T hT
    obtain ⟨W,_,hw,hcost⟩ := h.safe T hT
    exact le_trans (sum_le_sum_of_subset_of_nonneg hw (fun e _ _ => symCost_nonneg c e)) hcost

theorem Result.spanning {F : Links n} (h : Result c F) (hn : 0 < n) :
    IsSpanningTree (completeEdges (Fin n)) F := by
  have hedges : (graph F).edgeSet = (F : Set (Sym2 (Fin n))) := by
    rw [graph, edgeSet_fromEdgeSet]
    ext e
    exact ⟨fun he => he.1, fun he => ⟨he,h.offdiag _ he⟩⟩
  refine ⟨fun _ he => mem_completeEdges.mpr (h.offdiag _ he), ?_⟩
  change (graph F).IsTree
  rw [SimpleGraph.isTree_iff_connected_and_card, hedges, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_fin, h.card]
  exact ⟨h.connected, by omega⟩

end Reservations.Prim
