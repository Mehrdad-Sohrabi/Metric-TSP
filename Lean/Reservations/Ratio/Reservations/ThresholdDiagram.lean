import Reservations.ThresholdOffer
import Reservations.JoinedMerge

/-!
# The diagram at one threshold, up to three connectivity facts

On the hierarchy of a retained laminar family and the offer of
`ThresholdOffer`, all fields of `Diagram` follow from the heads of the
adjacencies except three, which are hypotheses here: each child cell and
each original side is joined by its primaries, and the virtual edges
connect the children at every node. The virtual edges are exactly the
pairs of designated heads of the adjacencies a node owns, so `virtual`
holds by definition, as does the first property of `Diagram.Virtual`.
With no auxiliary arcs the diagram is admissible.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap Purchase Purchase.Offer Cover Cover.CycleTree Hierarchy
open scoped Classical

variable {n : ℕ} {L : Family n} {count : ℕ}
  (root : Fin n) (heads : Fin count → Heads L) (labels : Fin count → Finset (Label n))

/-- The virtual edges at a node: the designated heads of an adjacency it owns. -/
def virtualAdj (p : L.Node) (d e : L.Child p) : Prop :=
  ∃ i, (heads i).owner = p ∧ ∃ b, d.val = (heads i).head b ∧ e.val = (heads i).head (!b)

/-- The diagram on the hierarchy of the family and the offer, given the three connectivity
facts. -/
def diagram (hn : 2 ≤ n)
    (connected : ∀ p d e, Relation.ReflTransGen (virtualAdj heads p) d e)
    (internal : ∀ (p : L.Node) (d : L.Child p),
      (offer root heads labels).Joined {x | L.cells.locate p x = some d})
    (original : ∀ i b, (offer root heads labels).Joined (↑(Family.lift ((heads i).side b)))) :
    Diagram (offer root heads labels) L.cells where
  top := ⟨univ,L.top⟩
  exterior := L.cells_exterior
  above := L.cells_above
  partition := L.cells_partition
  rootChild := L.cells_rootChild hn
  internal := internal
  region i b := ↑(Family.lift ((heads i).side b))
  original := original
  disjoint i := Finset.disjoint_coe.mpr (heads i).lift_apart
  within i b x hx := (heads i).within_node b x hx
  design i b := (heads i).head b
  child i b := ⟨(heads i).child b,rfl⟩
  contained i b x hx := (heads i).contained b x hx
  eligible := by
    rintro (p|q) i b e h
    · simp only [offer,Sum.elim_inl,Buy.primary.injEq] at h
      obtain ⟨hd,rfl⟩ := h
      obtain ⟨⟨d,h',t⟩,hl,hh,ht⟩ := p
      simp only at hd
      subst hd
      refine ⟨?_,?_⟩
      · rw [L.cells_node]
        exact Family.mem_lift.mpr ⟨h',hh,rfl⟩
      · exact Family.mem_lift.mpr ⟨t,ht,rfl⟩
    · simp [offer] at h
  adj := virtualAdj heads
  connected := connected
  virtual := by
    rintro p d e ⟨i,hi,b,hd,he⟩
    exact ⟨i,hi,b,hd,he⟩

variable {root heads labels}

/-- With no auxiliary arcs the diagram is admissible. -/
theorem diagram_admissible (hn : 2 ≤ n) {connected internal original} :
    (diagram root heads labels hn connected internal original).Admissible := by
  intro j A h
  exact absurd h (offer_no_aux root heads labels j A)

/-- The first primaries of each adjacency run from its first side to its second side. -/
theorem offer_links (i : Fin count) :
    (offer root heads labels).Links i (↑(Family.lift ((heads i).side false)))
      (↑(Family.lift ((heads i).side true))) := by
  rintro (p|q) e h
  · simp only [offer,Sum.elim_inl,Buy.primary.injEq] at h
    obtain ⟨hd,rfl⟩ := h
    obtain ⟨⟨d,h',t⟩,hl,hh,ht⟩ := p
    simp only at hd
    subst hd
    refine .inl ⟨?_,?_⟩
    · exact Family.mem_lift.mpr ⟨h',(heads i).inside false hh,rfl⟩
    · exact Family.mem_lift.mpr ⟨t,ht,rfl⟩
  · simp [offer] at h

end Reservations.Laminar
