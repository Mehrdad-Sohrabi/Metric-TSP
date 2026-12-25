import RecursiveTSP.ReferenceNesting

/-!
# Constructing the two partner edges for each retained shore

The two ordered views are exchanged by an involution. They have
disjoint sectors and jointly cover the whole boundary, including labels
incident to either copy of the root.
-/
noncomputable section
namespace RecursiveTSP.Retention
open Finset TSPGap
variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : RootEdge n} {R : Labels n}
    {A D E S : Shore n} {f g : Sym2 (Fin n)}

structure Pairing (x : Sym2 (Fin n) → ℝ) (r : RootEdge n) (R : Labels n) where
  S : Shore n
  D : Shore n
  E : Shore n
  f : Sym2 (Fin n)
  g : Sym2 (Fin n)
  A : Shore n
  L : Shore n
  tree : IsSpanningTree n R
  pair : BridgePair R f g A L
  cut : cutEdges S ∩ R = {f,g}
  small : cutSum x S ≤ 2.00025
  first : SplitWitness r S D
  second : SplitWitness r S E
  inside : full D R
  other : full E R
  firstEdge : f ∈ interface D S
  secondEdge : g ∈ interface E S
  firstOnly : g ∉ internalEdges D
  secondOnly : f ∉ internalEdges E
  bound : cutSum x D ≤ 2.017
  opposite : cutSum x E ≤ 2.017
  budget : (cutSum x D - 2) + (cutSum x E - 2) ≤ 0.017+0.00025

namespace Pairing
variable (p q : Pairing x r R)

def flip : Pairing x r R where
  S := p.S
  D := p.E
  E := p.D
  f := p.g
  g := p.f
  A := p.L
  L := p.A
  tree := p.tree
  pair := p.pair.flip
  cut := by rw [p.cut,pair_comm]
  small := p.small
  first := p.second
  second := p.first
  inside := p.other
  other := p.inside
  firstEdge := p.secondEdge
  secondEdge := p.firstEdge
  firstOnly := p.secondOnly
  secondOnly := p.firstOnly
  bound := p.opposite
  opposite := p.bound
  budget := by rw [add_comm]; exact p.budget

@[simp] theorem flip_flip : p.flip.flip = p := rfl

def labels := sector p.A p.L

theorem partition : p.labels ∪ p.flip.labels = cutEdges p.S :=
  p.pair.partition p.tree p.cut

theorem disjoint : Disjoint p.labels p.flip.labels := p.pair.disjoint

theorem contains : p.f ∈ internalEdges p.D := interface_internal _ _ p.firstEdge

theorem captures : interface p.D p.S ⊆ p.labels :=
  p.pair.captures p.tree p.cut p.inside p.contains p.firstOnly

theorem member : p.f ∈ cutEdges p.S ∩ R := mem_inter.mpr
  ⟨interface_subset _ _ p.firstEdge,p.pair.left.member⟩

theorem subset : p.labels ⊆ cutEdges p.S := p.partition ▸ subset_union_left

theorem upper (hx : x ∈ subtourLP n) :
    (∑ e ∈ p.labels, x e) ≤ 1 + 0.00025 + (cutSum x p.E-2)/2 := by
  have hsum : (∑ e ∈ p.labels, x e) + (∑ e ∈ p.flip.labels, x e) ≤ 2.00025 := by
    rw [← sum_union p.disjoint,p.partition]
    exact p.small
  have h := (p.second.interface_mass hx).trans
    (sum_le_sum_of_subset_of_nonneg p.flip.captures (fun e _ _ => hx.1 e))
  linarith only [hsum,h]

theorem partnerWitness : PartnerWitness x r p.labels :=
  ⟨p.S,p.D,p.E,p.first,p.second,p.captures,p.subset,p.disjoint.mono_right p.flip.captures,
    p.small,p.bound,p.budget⟩

def facing (hx : x ∈ subtourLP n) : Facing x r R p.f :=
  ⟨p.g,p.A,p.L,p.D,p.pair,p.first.avoid,p.contains,p.pair.avoids p.tree p.inside
    p.contains p.firstOnly,p.bound,by
      change (∑ e ∈ p.labels, x e) ≤ _
      linarith only [p.upper hx,p.opposite]⟩

def side : Bool := decide (r.u₀ ∈ p.A)

theorem facing_match (hx : x ∈ subtourLP n) {e : Sym2 (Fin n)} (he : p.f = e) :
    ∃ w : Facing x r R e, w.side = p.side ∧ w.labels = p.labels ∧ w.A = p.A ∧ w.L = p.L := by
  subst e
  exact ⟨p.facing hx,rfl,rfl,rfl,rfl⟩

theorem comparable (hx : x ∈ subtourLP n) (he : p.f = q.f) (hs : p.side = q.side) :
    p.A = q.A ∧ (p.L ⊆ q.L ∨ q.L ⊆ p.L) := by
  obtain ⟨v,hv,_,ha,hl⟩ := p.facing_match hx he
  rw [← ha,← hl]
  have ht : v.side = (q.facing hx).side := hv.trans hs
  exact ⟨v.same (q.facing hx) p.tree ht,v.comparable (q.facing hx) hx p.tree ht⟩

theorem nested (hx : x ∈ subtourLP n) (he : p.f = q.f) (hs : p.side = q.side) :
    p.labels ⊆ q.labels ∨ q.labels ⊆ p.labels := by
  obtain ⟨ha,hl⟩ := p.comparable q hx he hs
  unfold labels
  rw [ha]
  exact hl.symm.imp sector_subset sector_subset

theorem edge_unique : interface p.D p.S ∩ R = {p.f} := by
  ext e
  rw [mem_singleton]
  constructor
  · intro he
    have hs := mem_inter.mpr
      ⟨interface_subset p.D p.S (mem_inter.mp he).1,(mem_inter.mp he).2⟩
    rw [p.cut] at hs
    exact (mem_insert.mp hs).resolve_right fun h => p.firstOnly ((mem_singleton.mp h) ▸
      interface_internal p.D p.S (mem_inter.mp he).1)
  intro h
  rw [h]
  exact mem_inter.mpr ⟨p.firstEdge,p.pair.left.member⟩

theorem connected (h : p.S ⊆ p.D) : full p.S R := by
  have he : (interface p.D p.S ∩ R).card ≤ 1 := by rw [p.edge_unique,card_singleton]
  simpa [inter_eq_right.mpr h] using (p.inside.split p.tree p.first.first p.first.second he).2.1

theorem middle_of_connected (h : full p.S R) : p.S = middle p.A p.L :=
  p.pair.connected_side p.tree p.cut h

/-- Full connectivity of S forces it to be the middle component. Thus
increasing the distance of the partner increases the shore by inclusion. -/
theorem comparable_shores (hx : x ∈ subtourLP n) (he : p.f = q.f) (hs : p.side = q.side)
    (hp : full p.S R) (hq : full q.S R) : p.S ⊆ q.S ∨ q.S ⊆ p.S := by
  obtain ⟨ha,hl⟩ := p.comparable q hx he hs
  rw [p.middle_of_connected hp,q.middle_of_connected hq,ha,middle,middle]
  exact hl.symm.imp (fun h => compl_le_compl (union_subset_union (Subset.refl _) h))
    (fun h => compl_le_compl (union_subset_union (Subset.refl _) h))

theorem captures_larger (hx : x ∈ subtourLP n) (he : p.f = q.f) (hs : p.side = q.side)
    (hp : full p.S R) (hq : full q.S R) :
    interface q.S p.S ⊆ p.flip.labels := by
  have ha := (p.comparable q hx he hs).1
  have hsep : Disjoint p.A q.S := by
    rw [ha,q.middle_of_connected hq]
    exact middle_disj _ _
  have hmiddle : p.flip.labels = betweenEdges p.L p.S := by
    change betweenEdges p.L (middle p.L p.A) = _
    rw [middle_comm,p.middle_of_connected hp]
  rw [hmiddle]
  intro e he'
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he').2
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  have hl : u ∈ p.L := by
    by_contra h
    exact hn ((p.middle_of_connected hp).symm ▸
      (mem_middle.mpr ⟨disjoint_left.mp hsep.symm hu,h⟩ : u ∈ middle p.A p.L))
  exact mem_betweenEdges_pair.mpr (.inl ⟨hl,(mem_inter.mp hv).2⟩)

theorem exists_of_retain (w : Witnesses x r S) (hR : IsSpanningTree n R) (hr : w.retain R)
    (h₁ : cutSum x w.D₁ ≤ 2.017) (h₂ : cutSum x w.D₂ ≤ 2.017) :
    ∃ p : Pairing x r R, p.S = S ∧ p.D = w.D₁ ∧ p.E = w.D₂ := by
  have hD := Classical.byContradiction (fun h : ¬ full w.D₁ R => hr.2.1 (.inl h))
  have hE := Classical.byContradiction (fun h : ¬ full w.D₂ R => hr.2.1 (.inr h))
  obtain ⟨f,hf⟩ := card_pos.mp (w.first.cross hR hD)
  obtain ⟨g,hg⟩ := card_pos.mp (w.second.cross hR hE)
  obtain ⟨hf,hrf⟩ := mem_inter.mp hf
  obtain ⟨hg,hrg⟩ := mem_inter.mp hg
  have hn : f ≠ g := fun h => disjoint_left.mp w.separate hf (h.symm ▸ hg)
  have hcut : cutEdges S ∩ R = {f,g} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset
      (mem_inter.mpr ⟨interface_subset _ _ hf,hrf⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨interface_subset _ _ hg,hrg⟩))) ?_
    rw [hr.1]
    simp [hn]
  have hfi : g ∉ internalEdges w.D₁ := fun h => disjoint_left.mp w.separate
    ((interface_eq w.D₁ S).symm ▸ mem_inter.mpr ⟨h,interface_subset _ _ hg⟩) hg
  have hgi : f ∉ internalEdges w.D₂ := fun h => disjoint_left.mp w.separate hf
    ((interface_eq w.D₂ S).symm ▸ mem_inter.mpr ⟨h,interface_subset _ _ hf⟩)
  obtain ⟨A,L,hpair⟩ := BridgePair.exists_pair hR hrf hrg hn
  exact ⟨⟨S,w.D₁,w.D₂,f,g,A,L,hR,hpair,hcut,w.small,w.first,w.second,hD,hE,hf,hg,hfi,hgi,
    h₁,h₂,w.mainBudget⟩,rfl,rfl,rfl⟩

end Pairing
end RecursiveTSP.Retention
