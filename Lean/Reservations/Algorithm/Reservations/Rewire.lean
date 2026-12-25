import Reservations.Attachments

/-! # Replacing attachment edges without changing the ordinary list -/
noncomputable section
namespace Reservations.Incidence.Plan
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 1500000
variable {n m k : ℕ} {M N G : Edges n} {P : Plan n m}

def Preserves (M N : Edges n) :=
  ∀ A : Finset (Fin n), (∀ e ∈ N, e ∉ cutEdges A) → ∀ e ∈ M, e ∉ cutEdges A

namespace Preserves

theorem add (h : Preserves M N) (G : Edges n) : Preserves (M+G) (N+G) := by
  intro A hn e he
  rcases Multiset.mem_add.mp he with hm|hg
  · exact h A (fun f hf => hn _ (Multiset.mem_add.mpr (.inl hf))) e hm
  exact hn _ (Multiset.mem_add.mpr (.inr hg))

theorem trans (h : Preserves M N) (g : Preserves N G) : Preserves M G :=
  fun A hn => h A (g A hn)

theorem reach (h : Preserves M N) {a b : Fin n} (hab : (support M).Reachable a b) :
    (support N).Reachable a b := by
  classical
  by_contra bad
  let A := univ.filter (fun v => (support N).Reachable a v)
  have ha : a ∈ A := mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl _⟩
  have hb : b ∉ A := fun h => bad (mem_filter.mp h).2
  have miss : ∀ e ∈ N, e ∉ cutEdges A := by
    intro e he he'
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff''.mp he'
    have huv : u ≠ v := fun eq => mem_compl.mp hv (eq ▸ hu)
    have adj : (support N).Adj u v := ⟨he,huv⟩
    exact mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.trans adj.reachable⟩)
  obtain ⟨walk⟩ := hab
  obtain ⟨dart, -, hu, hv⟩ := walk.exists_boundary_dart {v | v ∈ A} ha hb
  exact h A miss _ dart.adj.1 (mem_cutEdges_iff''.mpr ⟨_,hu,_,mem_compl.mpr hv,rfl⟩)

theorem joined (h : Preserves M N) {V : Finset (Fin n)} (hV : Joined M V) :
    Joined N V :=
  fun _ ha _ hb => h.reach (hV _ ha _ hb)

theorem connected (h : Preserves M N) (hc : (support M).Connected) : (support N).Connected := by
  have : Nonempty (Fin n) := hc.nonempty
  exact ⟨fun a b => h.reach (hc.preconnected a b)⟩

end Preserves

def rewire (P : Plan n m) (N : Edges n) (h : Preserves P.G N)
    (hl : ∀ e ∈ N, ¬e.IsDiag) : Plan n m :=
  { P with
    G := N
    loopless := hl
    connected := ((h.add _).add _).connected P.connected
    parts := fun i => by
      have g : Preserves (before P.G P.a P.b i) (before N P.a P.b i) := (h.add _).add _
      exact ⟨g.joined (P.parts i).1,g.joined (P.parts i).2.1,g.joined (P.parts i).2.2⟩ }

end Reservations.Incidence.Plan
