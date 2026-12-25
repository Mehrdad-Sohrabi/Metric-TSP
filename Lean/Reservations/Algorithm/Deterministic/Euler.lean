module

public import MetricTSP.Algorithm.EulerCorrect

/-!
## Shortcutting a repaired multigraph

The reservations and cover procedures can return a multiset of edges with
arbitrary multiplicities. The shortcut must therefore handle that multiset
directly. All vertices belong to the connected spanning support.
-/

@[expose] public section

namespace Reservations
open MetricTSP

abbrev Edges := List (ℕ × ℕ)

def Represents {n : ℕ} (edges : Edges) (M : Multiset (Sym2 (Fin n))) : Prop :=
  (edges.map (fun e => s(e.1, e.2)) : Multiset (Sym2 ℕ)) = M.map (Sym2.map Fin.val)

structure Repaired {n : ℕ} (edges : Edges) (M : Multiset (Sym2 (Fin n))) : Prop where
  repr : Represents edges M
  loopless : ∀ e ∈ M, ¬ e.IsDiag
  even : ∀ v : Fin n, Even (mdeg M v)
  connected : (SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | e ∈ M}).Connected

/-- Connectivity forces a nonempty Euler walk on an edge multiset to span. -/
theorem all_visited {n : ℕ} {M : Multiset (Sym2 (Fin n))} {w : List (Fin n)}
    (hc : (SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | e ∈ M}).Connected)
    (hw : IsEulerWalk M w) (v : Fin n) : v ∈ w := by
  obtain ⟨u, rest, rfl⟩ := List.exists_cons_of_ne_nil hw.1
  by_cases h : v = u
  · exact List.mem_cons.mpr (Or.inl h)
  obtain ⟨path⟩ := hc.preconnected v u
  cases path with
  | nil => exact (h rfl).elim
  | @cons _ z _ hadj _ =>
    have he : s(v,z) ∈ M :=
      ((SimpleGraph.fromEdgeSet_adj (s := {e : Sym2 (Fin n) | e ∈ M})).mp hadj).1
    have hw' : s(v,z) ∈ walkEdges (u :: rest) := by
      rw [← Multiset.mem_coe, hw.2.2]
      exact he
    exact mem_of_mem_walkEdges hw' (Sym2.mem_mk_left v z)

/-- The verified executable shortcut applies also after deleting or replacing edges. -/
theorem shortcut_repaired {n : ℕ} (hn : 2 ≤ n) {c : Fin n → Fin n → ℕ}
    (hc : IsMetric c) {edges : Edges} {M : Multiset (Sym2 (Fin n))}
    (hr : Repaired edges M) :
    IsTour n (eulerShortcut n edges) ∧
    (tourCost c (eulerShortcut n edges) : ℝ) ≤ (M.map (symCost c)).sum := by
  have hw : IsEulerWalk M (eulerWalkFin n edges) :=
    eulerWalk_spec hn (edges := edges) hr.repr hr.loopless hr.even hr.connected
  have hall := all_visited hr.connected hw
  have ht := isTour_shortcut hall
  have hb := tourCost_shortcut_le_walkCost hn hc hw.1 hw.2.1 hall
  have heq : walkCost (symCost c) (eulerWalkFin n edges) = (M.map (symCost c)).sum := by
    change ((walkEdges (eulerWalkFin n edges) : Multiset (Sym2 (Fin n))).map (symCost c)).sum = _
    rw [hw.2.2]
  rw [heq, eulerWalkFin_map_val] at hb
  rw [eulerWalkFin_map_val] at ht
  exact ⟨ht, hb⟩

end Reservations
