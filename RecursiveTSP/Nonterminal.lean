import RecursiveTSP.ActiveGeometry
import RecursiveTSP.ActiveCover
import RecursiveTSP.PartnerBudgets
import RecursiveTSP.ThirdCase

/-!
# Nonterminal routing for the actual selected bundles

Fix the witnesses for each nonterminal, nondeferred cut independently of
the sampled and reference trees. For each retained odd cut, its two
partners pay the clean contributions through the common five tests.
-/
noncomputable section
namespace RecursiveTSP.Classification
open Finset TSPGap Retention Price Exterior CleanLabels
variable {n : ℕ} {x c : Sym2 (Fin n) → ℝ} {r : RootEdge n}
    {B : Bundles c x} {d : Grid c x} {μ : TreeDist n (r.restrict x)}
    {R T I J : Labels n} {S : Shore n}
    {links : ∀ h : ↥B.family, Link x r h.val}

theorem Secondary.cover (laws : ∀ h, BoundaryLaw μ (links h).data)
    (hx : x ∈ subtourLP n) (p : Pairing x r R) (hp : p.middleShore) (hs : Small x r p.S)
    (hg : p.g ∈ J) (he : cutSum x p.E ≤ 2.00025)
    (hj : Secondary links p.S J) (hr : BundleRanks links R J)
    (hT : μ.prob T ≠ 0) (ho : Odd (cutEdges p.S ∩ T).card) :
    CoveredPart links laws hx p T J := by
  rcases hj with hu | ⟨k,hk,A,U,V,hor,hsub,hm⟩
  · exact CoveredPart.unmarked hu
  obtain ⟨hU,hV,hd,hg',_,hcut⟩ := hr.orient k (hk hg) hg hor
  have hz : p.flip.zeroOK :=
    ⟨_,_,p.second,p.flip.captures,by linarith only [he]⟩
  let act : ActivePart links p := ⟨k,A,U,V,hor,hk hg,hs,hp,hsub,hm,hU,hV,Or.inl hz,
    p.budget_secondary hx hp hsub hd hU hV hg' hcut he B⟩
  exact act.covered laws hx hT ho hk

theorem Primary.cover (laws : ∀ h, BoundaryLaw μ (links h).data)
    (hx : x ∈ subtourLP n) (p : Pairing x r R) (hp : p.middleShore) (hs : Small x r p.S)
    (hg : p.g ∈ I) (hf : p.f ∈ J)
    (hi : Primary links p.S I) (hj : Secondary links p.S J)
    (hr : BundleRanks links R I) (hr' : BundleRanks links R J)
    (hT : μ.prob T ≠ 0) (ho : Odd (cutEdges p.S ∩ T).card) :
    CoveredPart links laws hx p T I := by
  rcases hi with hu | ⟨h,hi,A,U,V,hor,hsub,hA,hcut,hm⟩
  · exact CoveredPart.unmarked hu
  have hh : p.g ∈ h.val := hi ▸ hg
  obtain ⟨hU,hV,hd,hg',_,_⟩ := hr.orient h hh hg hor
  let act : ActivePart links p :=
    ⟨h,A,U,V,hor,hh,hs,hp,hsub,by linarith only [hm],hU,hV,Or.inr hA,
      p.budget_primary hx hp hsub hd hU hV hg' hcut B (Secondary.improved p hx hp hf hj hr')⟩
  exact act.covered laws hx hT ho hi.subset

theorem Chosen.cover (z : Chosen d links S) (laws : ∀ h, BoundaryLaw μ (links h).data)
    (hx : x ∈ subtourLP n) (hs : Small x r S)
    (hR : IsSpanningTree n R) (hT : μ.prob T ≠ 0)
    (ho : Odd (cutEdges S ∩ T).card) (hw : z.w.retain R) :
    Nonempty (PartnerCover (actualTests links laws hx R) hx S R T
      (cleanDiscount links laws hx T)) := by
  have h₂ := z.secondBound
  obtain ⟨p,hS,hD,hE⟩ := Pairing.exists_of_retain z.w hR hw z.firstBound
    (by linarith only [h₂])
  obtain ⟨hK,hI,hJ⟩ := z.rank R hw
  have he : cutSum x p.E ≤ 2.00025 := hE.symm ▸ h₂
  have hf : p.residualOK B := by
    rcases z.firstOK with h | ⟨h,hh,hi⟩
    · exact Or.inl (hD.symm ▸ h)
    rw [← hD,← hS] at hi
    exact Or.inr ⟨h,hh,hi ▸ p.firstEdge,hi.symm⟩
  have hg : p.flip.residualOK B := Or.inl
    (show cutSum x p.E ≤ 2.003 by linarith only [he])
  have hm : p.middleShore :=
    ⟨p.flip.connected (show p.S ⊆ p.E by rw [hS,hE]; exact z.larger.1),hS.symm ▸ hs.avoids⟩
  have hfi : p.f ∈ interface z.w.D₁ S := by rw [← hD,← hS]; exact p.firstEdge
  have hgj : p.g ∈ interface (z.w.D₂ ∩ z.K) S := by
    have ht : SplitWitness r p.S (p.E ∩ z.K) := by rw [hS,hE]; exact z.split
    simp only [← hE,← hS]
    exact p.flip.first_in_inter hK ht
  have hs' : Small x r p.S := hS.symm ▸ hs
  have ho' : Odd (cutEdges p.S ∩ T).card := by rwa [hS]
  have hi : Primary links p.S (interface z.w.D₁ S) := by rw [hS]; exact z.first
  have hj : Secondary links p.S (interface (z.w.D₂ ∩ z.K) S) := by rw [hS]; exact z.second
  have c₁ := Primary.cover laws hx p.flip hm hs' hfi hgj hi hj hI hJ hT ho'
  have c₂ := Secondary.cover laws hx p hm hs' hgj he hj hJ hT ho'
  rw [← hS]
  exact ⟨coverParts p hf hg c₁ c₂ (by rw [hS]; exact z.residual)⟩

theorem remaining_covered (a : Actual d links)
    (laws : ∀ h, BoundaryLaw μ (links h).data) (hs : Remaining d links laws a.hx S) :
    ∃ w : Witnesses x r S, ∀ R, IsSpanningTree n R → ∀ T, μ.prob T ≠ 0 →
      Odd (cutEdges S ∩ T).card → w.retain R →
      Nonempty (PartnerCover (actualTests links laws a.hx R) a.hx S R T
        (cleanDiscount links laws a.hx T)) := by
  rcases a.three_cases hs.1 (fun h => hs.2 (Or.inl h)) with
    ⟨Q,hq,hlt,D,hd,he,hD⟩ | ⟨P,Q,hp,hq,hne,hj⟩
  · obtain ⟨z⟩ := choose_larger a laws hs.1 (fun h => hs.2 (Or.inr h)) hq hlt hd he hD
    exact ⟨z.w,fun _ hR _ hT => z.cover laws a.hx hs.1 hR hT⟩
  exact third_case a laws hs.1 hp hq hne hj

/-- The concrete nonterminal construction, including the event rate
estimates for the reference tree, needs no additional routing hypothesis. -/
theorem partner_routing (a : Actual d links) (laws : ∀ h, BoundaryLaw μ (links h).data)
    (_hμ : IsMaxEntropyLimit μ) (ν : TreeDist n (referencePoint r x)) :
    Nonempty (PartnerRouting d links laws a.hx ν) := by
  refine ⟨⟨fun _ hs => Classical.choose (remaining_covered a laws hs),
    actualTests links laws a.hx,?_⟩⟩
  intro R hR T hT S hs
  exact Classical.choose_spec (remaining_covered a laws hs) R
    (ν.support_spanningTree R hR) T hT

end RecursiveTSP.Classification
