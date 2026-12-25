import Deterministic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Exchange along the first crossing of a path

The comparison graph may be any connected spanning edge set containing
the chosen forest. After adjoining a cheapest crossing edge to the forest,
one can change the comparison graph without increasing its cost.
-/

namespace Reservations.Prim
open MetricTSP Finset SimpleGraph

abbrev Vertices (n : ℕ) := Finset (Fin n)
abbrev Links (n : ℕ) := Finset (Sym2 (Fin n))
abbrev Cost (n : ℕ) := Sym2 (Fin n) → ℝ

variable {n : ℕ}

def graph (F : Links n) := SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))

lemma adj_iff {F : Links n} {u v : Fin n} :
    (graph F).Adj u v ↔ s(u,v) ∈ F ∧ u ≠ v :=
  SimpleGraph.fromEdgeSet_adj _

lemma graph_mono {F H : Links n} (h : F ⊆ H) : graph F ≤ graph H :=
  SimpleGraph.fromEdgeSet_mono h

lemma crossing {G : SimpleGraph (Fin n)} {v u : Fin n} (p : G.Walk v u)
    {S : Vertices n} (hv : v ∉ S) (hu : u ∈ S) :
    ∃ i ∈ S, ∃ j ∉ S, s(i,j) ∈ p.edges := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b _ _ q ih =>
    by_cases hb : b ∈ S
    · refine ⟨b,hb,a,hv,?_⟩
      rw [SimpleGraph.Walk.edges_cons, Sym2.eq_swap]
      exact List.mem_cons_self ..
    obtain ⟨i,hi,j,hj,he⟩ := ih hb hu
    exact ⟨i,hi,j,hj, List.mem_cons_of_mem _ he⟩

def Internal (S : Vertices n) (F : Links n) : Prop :=
  ∀ i j, s(i,j) ∈ F → i ∈ S ∧ j ∈ S

def Safeguard (d : Cost n) (F : Links n) : Prop :=
  ∀ T : Links n, (graph T).Connected →
    ∃ W : Links n, (graph W).Connected ∧ F ⊆ W ∧ ∑ e ∈ W, d e ≤ ∑ e ∈ T, d e

lemma exchange {d : Cost n} {S : Vertices n} {F : Links n}
    (hF : Internal S F) (hs : Safeguard d F)
    {u v : Fin n} (hu : u ∈ S) (hv : v ∉ S)
    (hmin : ∀ i ∈ S, ∀ j ∉ S, d s(u,v) ≤ d s(i,j)) :
    Safeguard d (insert s(u,v) F) := by
  intro T hT
  obtain ⟨W,hW,hw,hcost⟩ := hs T hT
  by_cases he : s(u,v) ∈ W
  · exact ⟨W,hW,insert_subset he hw,hcost⟩
  let U : Links n := insert s(u,v) W
  have hsub : graph W ≤ graph U := graph_mono (subset_insert _ _)
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  have hadj : (graph U).Adj u v := adj_iff.mpr ⟨mem_insert_self _ _, huv⟩
  obtain ⟨p,hp⟩ := (hW.preconnected v u).exists_isPath
  have hne : s(u,v) ∉ (p.mapLe hsub).edges := by
    rw [Walk.edges_mapLe_eq_edges]
    exact fun h => he (adj_iff.mp (p.adj_of_mem_edges h)).1
  let C := Walk.cons hadj (p.mapLe hsub)
  have hc : C.IsCycle := (Walk.cons_isCycle_iff _ _).mpr ⟨hp.mapLe hsub, hne⟩
  obtain ⟨i,hi,j,hj,hij⟩ := crossing p hv hu
  have hmem : s(i,j) ∈ W := (adj_iff.mp (p.adj_of_mem_edges hij)).1
  have hcie : s(i,j) ∈ C.edges := by
    unfold C
    rw [Walk.edges_cons, Walk.edges_mapLe_eq_edges]
    exact List.mem_cons_of_mem _ hij
  have hnb : ¬ (graph U).IsBridge s(i,j) :=
    fun h => h.notMem_edges_of_isCycle hc hcie
  have hdel := (hW.mono hsub).preconnected.connected_deleteEdges_of_not_isBridge hnb
  have hmono : (graph U).deleteEdges {s(i,j)} ≤ graph (U.erase s(i,j)) := by
    intro a b hab
    obtain ⟨had, hn⟩ := SimpleGraph.deleteEdges_adj.mp hab
    obtain ⟨hm, hnab⟩ := adj_iff.mp had
    exact adj_iff.mpr ⟨mem_erase.mpr ⟨hn,hm⟩, hnab⟩
  refine ⟨U.erase s(i,j), hdel.mono hmono, ?_, ?_⟩
  · intro f hf
    refine mem_erase.mpr ⟨?_, insert_subset (mem_insert_self _ _) (hw.trans (subset_insert _ _)) hf⟩
    intro h
    subst f
    rcases mem_insert.mp hf with hsame | hprev
    · exact he (hsame ▸ hmem)
    · exact hj (hF i j hprev).2
  · have hr := sum_erase_add U d (mem_insert_of_mem hmem : s(i,j) ∈ U)
    have hadd : ∑ e ∈ U, d e = d s(u,v) + ∑ e ∈ W, d e := sum_insert he
    linarith only [hr,hadd,hmin i hi j hj,hcost]

end Reservations.Prim
