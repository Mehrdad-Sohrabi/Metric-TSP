import Reservations.PathSoftOwner

/-! # Geometry of the interaction graph

Use a core edge crossing the two branches at an interior witness.
Its endpoints cannot themselves be interior witnesses. Confinement
then puts the entire connected component on the intervening path. -/
noncomputable section
namespace Reservations.Bands.Residual.Soft
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 1500000
set_option maxRecDepth 8400
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
  {J W B : Finset V} {u a b i j v x y : V}

def EligibleSites (G H : SimpleGraph V) (J W : Finset V) :=
  ∀ u ∈ W, ∃ p q, Interior G H J u p q

theorem EligibleSites.sub (h : EligibleSites G H J W) : W ⊆ J := by
  intro u hu
  obtain ⟨p,q,e⟩ := h u hu
  exact e.inside

theorem corridor (h : Biconnected G J) (le : H ≤ G) (hc : connectedOn H J)
    (f : EligibleSites G H J W) (hu : u ∈ W) :
    ∃ a ∈ J, a ∉ W ∧ ∃ b ∈ J, b ∉ W ∧ a ≠ b ∧ ∃ B ⊆ J, Segment H B a b ∧
      cluster G W u ⊆ B := by
  obtain ⟨p,q,d⟩ := f u hu
  let side := fun i => (remaining H (J.erase u)).Reachable p i
  have hn : side p ≠ side q := fun he => d.separated (Eq.mp he (show side p from Reachable.refl _))
  obtain ⟨a,ha,b,hb,edge,diff⟩ :=
    broken_edge (h.core_biconnected.erase u d.inside) d.flip.right.1 d.right.1 hn
  have sep : ¬(remaining H (J.erase u)).Reachable a b :=
    fun hr => diff (propext ⟨fun r => r.trans hr,fun r => r.trans hr.symm⟩)
  have out {v w : V} (hv : v ∈ J.erase u) (hw : w ∈ J.erase u)
      (he : (core G J).Adj v w) (hn : ¬(remaining H (J.erase u)).Reachable v w) :
      v ∉ W := by
    intro inside
    obtain ⟨r,s,e⟩ := f v inside
    have hit : w ∈ usable G J v := mem_usable.mpr ⟨(mem_erase.mp hw).2,he⟩
    rw [e.full,mem_insert,mem_singleton] at hit
    have adj : H.Adj v w := hit.elim (fun a => a.symm ▸ e.flip.matched hc)
      (fun a => a.symm ▸ e.matched hc)
    exact hn ((show (remaining H (J.erase u)).Adj v w from ⟨adj,hv,hw⟩).reachable)
  have offA := out ha hb edge sep
  have offB := out hb ha edge.symm (fun e => sep e.symm)
  obtain ⟨B,sub,path⟩ := segment_of_reachable (mem_erase.mp ha).2 (mem_erase.mp hb).2
    (hc _ (mem_erase.mp ha).2 _ (mem_erase.mp hb).2)
  have center : u ∈ B := Classical.byContradiction fun away =>
    sep ((path.connected _ path.left _ path.right).mono
      (remaining_mono _ (subset_erase.mpr ⟨sub,away⟩)))
  refine ⟨a,(mem_erase.mp ha).2,offA,b,(mem_erase.mp hb).2,offB,edge.ne,B,sub,path,?_⟩
  intro v hv
  refine propagate_reachable (mem_cluster.mp hv).2 (fun t => t ∈ B) center ?_
  intro x y hx adj
  obtain ⟨r,s,e⟩ := f x adj.2.1
  exact enclosed h le path sub edge.1 e hx
    (fun he => offA (he ▸ adj.2.1)) (fun he => offB (he ▸ adj.2.1))
    (f.sub adj.2.2) adj.1

variable [Fintype V]

/-- A path vertex belongs to every connected set joining its
endpoints. This is the form of the test used by the machine. -/
theorem corridor_test (path : Segment H B a b) (acyclic : H.IsAcyclic) (ne : a ≠ b)
    (hi : i ∈ B) : ¬Avoid H i a b := separates path acyclic ne hi

def priorSet (H : SimpleGraph V) (W : Finset V) (a i : V) :=
  W.filter fun z => Avoid H i a z

theorem avoid_other (ax : a ≠ x) (p : Avoid H x a y) : y ≠ x :=
  propagate_reachable p (fun t => t ≠ x) ax (fun _ _ _ h => (mem_erase.mp h.2.2).1)

theorem prior_lt (ha : a ∉ W) (hx : x ∈ W)
    (yes : Avoid H y a x) (sep : ¬Avoid H x a y) :
    (priorSet H W a x).card < (priorSet H W a y).card := by
  have ax : a ≠ x := fun e => ha (e.symm ▸ hx)
  have earlier (z) (hz : Avoid H x a z) : Avoid H y a z := by
    let U := cluster H (univ.erase x) a
    have aU : a ∈ U := cluster_self _ (mem_erase.mpr ⟨ax,mem_univ _⟩)
    have zU : z ∈ U := mem_cluster.mpr
      ⟨mem_erase.mpr ⟨avoid_other ax hz,mem_univ _⟩,hz⟩
    exact avoid (cluster_connected _ (mem_erase.mpr ⟨ax,mem_univ _⟩)) aU zU
      (fun h => sep (mem_cluster.mp h).2)
  refine card_lt_card ⟨fun z hz => mem_filter.mpr
    ⟨(mem_filter.mp hz).1,earlier z (mem_filter.mp hz).2⟩,?_⟩
  intro bad
  have no := (mem_filter.mp (bad (mem_filter.mpr ⟨hx,yes⟩))).2
  exact avoid_other ax no rfl

theorem prior_compare (path : Segment H B a b) (acyclic : H.IsAcyclic) (ne : a ≠ b)
    (off : a ∉ W) (sub : W ⊆ B) (hx : x ∈ W) (hy : y ∈ W) (diff : x ≠ y) :
    (Avoid H y a x ∧ ¬Avoid H x a y ∧ (priorSet H W a x).card < (priorSet H W a y).card) ∨
    (Avoid H x a y ∧ ¬Avoid H y a x ∧ (priorSet H W a y).card < (priorSet H W a x).card) := by
  have ax : a ≠ x := fun e => off (e.symm ▸ hx)
  have ay : a ≠ y := fun e => off (e.symm ▸ hy)
  have after : Avoid H a x y := avoid (path.erase_left ne)
    (mem_erase.mpr ⟨ax.symm,sub hx⟩) (mem_erase.mpr ⟨ay.symm,sub hy⟩) (notMem_erase _ _)
  rcases one_first path.connected path.left (sub hx) diff with yes|yes
  · have no : ¬Avoid H x a y :=
      between path acyclic ne path.left (sub hy) (sub hx) ay diff.symm ax
        (show Avoid H a y x from Reachable.symm after) yes
    exact .inl ⟨yes,no,prior_lt off hx yes no⟩
  have no : ¬Avoid H y a x :=
    between path acyclic ne path.left (sub hx) (sub hy) ax diff ay after yes
  exact .inr ⟨yes,no,prior_lt off hy yes no⟩

end Reservations.Bands.Residual.Soft
#print axioms Reservations.Bands.Residual.Soft.corridor
#print axioms Reservations.Bands.Residual.Soft.prior_compare
