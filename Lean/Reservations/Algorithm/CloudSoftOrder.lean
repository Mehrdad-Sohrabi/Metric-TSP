import CloudSoftGeometry

/-! # Noncrossing order recovered from deletion tests

For each connected component choose an endpoint of a tree segment
containing it. Count the component vertices strictly preceding each
candidate on this segment. Every candidate skipped by a chord has
all its neighbours on the chord's own tree segment. -/
noncomputable section
namespace Reservations.Bands.Residual.Soft
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 1700000
set_option maxRecDepth 8400
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : SimpleGraph V}
  {J W C : Finset V} {a b x y z w : V}

def Anchor (H : SimpleGraph V) (J C : Finset V) (a : V) : Prop :=
  a ∈ J ∧ a ∉ C ∧ ∃ b ∈ J, b ∉ C ∧ a ≠ b ∧ ∀ i ∈ C, ¬Avoid H i a b

theorem anchored (h : Biconnected G J) (le : H ≤ G) (hc : connectedOn H J)
    (hf : H.IsAcyclic) (f : EligibleSites G H J W) (hx : x ∈ W) :
    ∃ a, Anchor H J (cluster G W x) a := by
  obtain ⟨a,ha,ao,b,hb,bo,ne,_,_,s,sub⟩ := corridor h le hc f hx
  exact ⟨a,ha,fun ha => ao (mem_cluster.mp ha).1,b,hb,fun hb => bo (mem_cluster.mp hb).1,
    ne,fun i hi => corridor_test s hf ne (sub hi)⟩

def place (H : SimpleGraph V) (C : Finset V) (a x : V) := (priorSet H C a x).card

theorem Anchor.compare (a₀ : Anchor H J C a) (hc : connectedOn H J) (hf : H.IsAcyclic)
    (hx : x ∈ C) (hy : y ∈ C) (diff : x ≠ y) :
    (Avoid H y a x ∧ ¬Avoid H x a y ∧ place H C a x < place H C a y) ∨
    (Avoid H x a y ∧ ¬Avoid H y a x ∧ place H C a y < place H C a x) := by
  obtain ⟨ha,off,b,hb,_,ne,hit⟩ := a₀
  obtain ⟨B,_,path⟩ := segment_of_reachable ha hb (hc a ha b hb)
  have sub : C ⊆ B := fun i hi => by
    by_contra no
    exact hit i hi (avoid path.connected path.left path.right no)
  exact prior_compare path hf ne off sub hx hy diff

theorem Anchor.earlier (a₀ : Anchor H J C a) (hc : connectedOn H J) (hf : H.IsAcyclic)
    (hx : x ∈ C) (hy : y ∈ C) (lt : place H C a x < place H C a y) :
    Avoid H y a x ∧ ¬Avoid H x a y := by
  have ne : x ≠ y := fun e => (ne_of_lt lt) (congrArg (place H C a) e)
  rcases a₀.compare hc hf hx hy ne with h|h
  · exact ⟨h.1,h.2.1⟩
  exact (lt_asymm lt h.2.2).elim

theorem Anchor.non_crossing (a₀ : Anchor H J C a) (h : Biconnected G J)
    (le : H ≤ G) (hc : connectedOn H J) (hf : H.IsAcyclic) (f : EligibleSites G H J C)
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (hw : w ∈ C)
    (xy : place H C a x < place H C a y) (yz : place H C a y < place H C a z)
    (zw : place H C a z < place H C a w) (xz : G.Adj x z) (yw : G.Adj y w) : False := by
  have ex := (a₀.earlier hc hf hx hy xy).1
  have nz := (a₀.earlier hc hf hy hz yz).2
  have pw := (a₀.earlier hc hf hz hw zw).1
  have ew := (a₀.earlier hc hf hx hw ((xy.trans yz).trans zw)).1
  obtain ⟨B,sub,path⟩ := segment_of_reachable (f.sub hx) (f.sub hz)
    (hc _ (f.sub hx) _ (f.sub hz))
  have mem : y ∈ B := by
    by_contra off
    exact nz (Reachable.trans ex (avoid path.connected path.left path.right off))
  have ne₁ : y ≠ x := fun e => (ne_of_lt xy) (congrArg (place H C a) e.symm)
  have ne₂ : y ≠ z := fun e => (ne_of_lt yz) (congrArg (place H C a) e)
  obtain ⟨p,q,d⟩ := f y hy
  have atW := enclosed h le path sub xz d mem ne₁ ne₂ (f.sub hw) yw
  exact separates path hf xz.ne atW (Reachable.trans (Reachable.symm ew) pw)

/-- The combinatorial interface used by the score table. -/
structure Layout (G : SimpleGraph V) (W : Finset V) (N : ℕ) (p : V → ℕ) : Prop where
  range : ∀ x ∈ W, 0 < p x ∧ p x ≤ N
  inj : ∀ x ∈ W, ∀ y ∈ W, p x = p y → x = y
  planar : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, ∀ w ∈ W,
    p x < p y → p y < p z → p z < p w → G.Adj x z → G.Adj y w → False

end Reservations.Bands.Residual.Soft
#print axioms Reservations.Bands.Residual.Soft.anchored
#print axioms Reservations.Bands.Residual.Soft.Anchor.non_crossing
