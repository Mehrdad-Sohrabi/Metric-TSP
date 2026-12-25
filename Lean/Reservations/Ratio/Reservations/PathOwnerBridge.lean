import Reservations.PathOwnerSides

/-!
# Owners lie on bridge strings (draft line 2492)

A string survives if it lies on a cycle of strings after suppression; otherwise it is a
bridge string. Direct edges (core edges between two terminals) do not count. For an ordinary
vertex `u` the string through `u` survives exactly when the two core neighbours of `u` are
still joined after deleting `u` by edges of strings, the core edges with an ordinary end
(`stringGraph`, `Survives`).

The draft says owners lie on bridge strings and that every owner has a chord to its set `P_u`
of pendant isolates. The first follows from the second: an isolate has no ordinary core
neighbour, so no string ends at it, while the chord's ends separate the block (`chord_bridge`).
Hence `owner_bridge`.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
open RecursiveTSP.Price.Exposure
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {J : Finset (Piece n)} {X u : Piece n}

/-- The edges of strings: core edges with an ordinary end. Direct edges are left out. -/
def stringGraph (J : Finset (Piece n)) : SimpleGraph (Piece n) where
  Adj v w := (core R.graph J).Adj v w ∧ (v ∈ q.ordinary ∨ w ∈ q.ordinary)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem stringGraph_le (J : Finset (Piece n)) : q.stringGraph J ≤ core R.graph J :=
  fun _ _ h => h.1

/-- The string through the ordinary vertex `u` lies on a cycle of strings: after deleting `u`
its core neighbours are still joined by edges of strings. -/
def Survives (J : Finset (Piece n)) (u : Piece n) : Prop :=
  ∀ a ∈ J.filter ((core R.graph J).Adj u), ∀ b ∈ J.filter ((core R.graph J).Adj u),
    (remaining (q.stringGraph J) (J.erase u)).Reachable a b

/-- An ordinary vertex with a chord to an isolate lies on a bridge string. -/
theorem chord_bridge (hj : J ∈ q.cyclic) (hX : X ∈ q.isolates J) (huJ : u ∈ J)
    (hu : u ∈ q.ordinary) (he : R.graph.Adj u X) : ¬ q.Survives J u := by
  set G := core R.graph J with hG
  set L := (J.erase u).erase X with hL
  have hJb := (mem_filter.mp hj).1
  have hb : Biconnected G J := (mem_filter.mp hj).2.core_biconnected
  obtain ⟨hXT,hXi⟩ := mem_filter.mp hX
  have hXJ : X ∈ J := (mem_sdiff.mp hXT).1
  have hXo : X ∉ q.ordinary := (mem_sdiff.mp hXT).2
  have huX : u ≠ X := fun h => hXo (h ▸ hu)
  obtain ⟨hna,hsep⟩ := q.chord_isolate_sep hXi huJ hu he
  have hdu : (J.filter (G.Adj u)).card = 2 := by
    rw [hG,core_neighbors]; exact q.ordinary_degree hJb huJ hu
  obtain ⟨a,b,hab,haL,hbL,hba,-⟩ := split_two hb huJ hXJ huX hdu hna hsep
  intro hs
  have ha : a ∈ J.filter (G.Adj u) := by rw [hab]; exact mem_insert_self _ _
  have hb' : b ∈ J.filter (G.Adj u) := by rw [hab]; exact mem_insert_of_mem (mem_singleton_self _)
  have hr := hs a ha b hb'
  -- a path of strings avoiding `u` never reaches `X`, so it stays in `J - u - X`
  have key := propagate_reachable hr
    (fun v => v ∈ L ∧ (remaining G L).Reachable a v) ⟨haL,SimpleGraph.Reachable.refl _⟩ (by
      rintro v w ⟨hvL,hrv⟩ ⟨hvw,hvJ,hwJ⟩
      have hwX : w ≠ X := by
        rintro rfl
        rcases hvw.2 with hvo|hwo
        · exact q.isolate_core_adj hXi (mem_erase.mp hvJ).2 hvo hvw.1.symm
        · exact hXo hwo
      have hwL : w ∈ L := mem_erase.mpr ⟨hwX,hwJ⟩
      exact ⟨hwL,hrv.trans (show (remaining G L).Adj v w from ⟨hvw.1,hvL,hwL⟩).reachable⟩)
  exact hba (mem_cluster.mpr ⟨hbL,key.2⟩)

/-- The draft's "owners lie on bridge strings": an owner `u` has a chord to an isolate of its
set `P_u` of pendant isolates. -/
theorem owner_bridge (hj : J ∈ q.cyclic) {Pu : Finset (Piece n)} (hP : Pu ⊆ q.isolates J)
    (huJ : u ∈ J) (hu : u ∈ q.ordinary) (hchord : ∃ X ∈ Pu, R.graph.Adj u X) :
    ¬ q.Survives J u := by
  obtain ⟨X,hX,he⟩ := hchord
  exact q.chord_bridge hj (hP hX) huJ hu he

end Reservations.Bands.Region.Schedule
