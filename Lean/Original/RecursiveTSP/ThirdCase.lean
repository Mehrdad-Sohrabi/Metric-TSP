import RecursiveTSP.Farthest
import RecursiveTSP.OddShore

/-!
# Nonterminal cuts with two minimal splits

Both interfaces witness the odd shore. On either of them every marked
label belongs to a bundle whose extremal shore is exactly the cut.
Only the small remainder can therefore carry a clean discount.
-/
noncomputable section
namespace RecursiveTSP.Classification
open TSPGap Finset Price Retention Geometry Exterior CleanLabels Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {d : Grid c x} {μ : TreeDist n (r.restrict x)}
  {links : ∀ h : ↥B.family, Link x r h.val} {S P Q : Shore n}

theorem third_case (a : Actual d links) (laws : ∀ h, BoundaryLaw μ (links h).data)
    (hs : Small x r S) (hp : Minimal d r S P) (hq : Minimal d r S Q) (hne : P ≠ Q)
    (hj : ∀ h : ↥B.family, ∀ e ∈ h.val, e ∈ interface P S ∪ interface Q S →
      S = (links h).U ∨ S = (links h).V) :
    ∃ w : Witnesses x r S, ∀ R, IsSpanningTree n R → ∀ T, μ.prob T ≠ 0 →
      Odd (cutEdges S ∩ T).card → w.retain R →
      Nonempty (PartnerCover (actualTests links laws a.hx R) a.hx S R T
        (cleanDiscount links laws a.hx T)) := by
  have h₁ := (node_bounds a.hx a.h₁ hp.node).2
  have h₂ := (node_bounds a.hx a.h₁ hq.node).2
  have hd : Disjoint (interface P S) (interface Q S) :=
    disjoint_interfaces ((hp.disjoint hq hne).mono sdiff_subset sdiff_subset)
  let w : Witnesses x r S :=
    ⟨P,Q,∅,hs.avoids,hs.mass,hp.split,hq.split,hd,by linarith only [h₁,h₂],by simp,by norm_num⟩
  refine ⟨w,?_⟩
  intro R hR T hT ho hw
  obtain ⟨p,hS,hD,hE⟩ := Pairing.exists_of_retain w hR hw
    (show cutSum x P ≤ 2.017 by linarith only [h₁])
    (show cutSum x Q ≤ 2.017 by linarith only [h₂])
  have hf : p.residualOK B := Or.inl (hD.symm ▸ h₁)
  have hg : p.flip.residualOK B := Or.inl (show cutSum x p.E ≤ 2.003 by rw [hE]; exact h₂)
  let fr : Frontier (actualTests links laws a.hx R) S R := {
    f := p.f
    g := p.g
    F := p.labels
    G := p.flip.labels
    hf := hS ▸ p.member
    hg := by rw [← hS]; exact p.flip.member
    left := p.in_residual hf a.hx
    right := p.flip.in_residual hg a.hx
    boundary := by rw [← hS]; exact p.partition
    disjoint := p.disjoint
  }
  refine ⟨{
    frontier := fr
    remainder := cutEdges S \ (interface P S ∪ interface Q S)
    residual := remainder_mass hs.mass (interface_subset _ _) (interface_subset _ _) hd
      (by linarith only [hp.mass a.hx a.h₁,hq.mass a.hx a.h₁])
    groups := fun _ _ => ∅
    mass := by intros; rw [sum_empty]; norm_num
    support := ?_
  }⟩
  intro e he hn hr
  have hi : e ∈ interface P S ∪ interface Q S :=
    by_contra fun h => hr (mem_sdiff.mpr ⟨he,h⟩)
  have hm : e ∈ B.marked := by_contra fun h => hn (unmarked_zero links laws a.hx h T)
  obtain ⟨H,hH,hh⟩ := mem_biUnion.mp hm
  exact (hn (odd_zero links laws a.hx ⟨H,hH⟩ hh hT ho (hj ⟨H,hH⟩ _ hh hi))).elim

end RecursiveTSP.Classification
