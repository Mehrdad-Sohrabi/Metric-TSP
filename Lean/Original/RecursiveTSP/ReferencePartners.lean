import RecursiveTSP.ReferenceTree
/-!
# Partners and the middle component

Two distinct reference edges have disjoint outer components A and L.
The cut with exactly those two reference edges is the boundary of the
middle component. Its labels partition into links to A and links to L.
-/
noncomputable section
namespace RecursiveTSP.Retention
open Finset TSPGap
variable {n : ℕ} {A B D S L : Shore n} {R : Labels n} {f g : Sym2 (Fin n)}

theorem Bridge.outside (h : Bridge R f A) (hR : IsSpanningTree n R) (hg : g ∈ R) (hne : g ≠ f)
    (hnot : g ∉ internalEdges A) : g ∈ internalEdges Aᶜ := by
  have hc : g ∉ cutEdges A := fun h' => hne (h.unique h' hg)
  have hn : ¬g.IsDiag := hR.1 _ hg
  induction g using Sym2.ind with
  | _ u v =>
    rw [mem_internalEdges_pair]
    rw [mem_internalEdges_pair] at hnot
    rw [mem_cutEdges_pair] at hc
    rw [Sym2.mk_isDiag_iff] at hn
    simp only [mem_compl]
    tauto

theorem Bridge.not_internal (h : Bridge R f A) : f ∉ internalEdges A := by
  have hc := h.crossing
  induction f using Sym2.ind with
  | _ u v =>
    rw [mem_cutEdges_pair] at hc
    rw [mem_internalEdges_pair]
    tauto

theorem Bridge.touches (h : Bridge R f A) (hd : Disjoint A D) : f ∉ internalEdges D := by
  have hc := h.crossing
  induction f using Sym2.ind with
  | _ u v =>
    intro hi
    have hm := mem_internalEdges_pair.mp hi
    rcases mem_cutEdges_pair.mp hc with h | h
    · exact disjoint_left.mp hd h.1 hm.2.1
    exact disjoint_left.mp hd h.1 hm.2.2

def middle (A L : Shore n) := (A ∪ L)ᶜ
def sector (A L : Shore n) := betweenEdges A (middle A L)

theorem mem_middle {v : Fin n} : v ∈ middle A L ↔ v ∉ A ∧ v ∉ L := by simp [middle]

theorem middle_comm (A L : Shore n) : middle A L = middle L A := by
  rw [middle,middle,union_comm]

theorem middle_disj (A L : Shore n) : Disjoint A (middle A L) :=
  disjoint_left.mpr fun _ ha hm => (mem_middle.mp hm).1 ha

/-- Two outer components at opposite ends of a two-edge deletion. -/
structure BridgePair (R : Labels n) (f g : Sym2 (Fin n)) (A L : Shore n) : Prop where
  left : Bridge R f A
  right : Bridge R g L
  diff : f ≠ g
  sep : Disjoint A L

namespace BridgePair
variable (w : BridgePair R f g A L)

theorem flip (w : BridgePair R f g A L) : BridgePair R g f L A :=
  ⟨w.right,w.left,w.diff.symm,w.sep.symm⟩

theorem first_endpoint (hR : IsSpanningTree n R) (hf : f ∈ R) (hg : g ∈ R)
    (hne : f ≠ g) : ∃ A, Bridge R f A ∧ g ∉ internalEdges A := by
  obtain ⟨A,h⟩ := Bridge.exists_side hR hf
  by_cases hg' : g ∈ internalEdges A
  · refine ⟨Aᶜ,h.flip,?_⟩
    intro hh
    induction g using Sym2.ind with
    | _ u v =>
      exact (mem_compl.mp (mem_internalEdges_pair.mp hh).2.1) (mem_internalEdges_pair.mp hg').2.1
  exact ⟨A,h,hg'⟩

theorem exists_pair (hR : IsSpanningTree n R) (hf : f ∈ R) (hg : g ∈ R)
    (hne : f ≠ g) : ∃ A L, BridgePair R f g A L := by
  obtain ⟨A,hA,hga⟩ := first_endpoint hR hf hg hne
  obtain ⟨L,hL,hfl⟩ := first_endpoint hR hg hf hne.symm
  refine ⟨A,L,hA,hL,hne,?_⟩
  rcases hL.whole hR (hA.connected hR) hga with hs | hs
  · exact (hA.touches (D := Lᶜ) (Disjoint.mono_left hs disjoint_compl_right)
      (hL.outside hR hf hne hfl)).elim
  exact hs

include w in
theorem no_between : betweenEdges A L ∩ R = ∅ := by
  refine eq_empty_of_forall_notMem fun e he => ?_
  obtain ⟨he,hr⟩ := mem_inter.mp he
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
  have h₁ := w.left.unique (mem_cutEdges_pair.mpr
    (Or.inl ⟨hu,disjoint_left.mp w.sep.symm hv⟩)) hr
  have h₂ := w.right.unique (mem_cutEdges_pair.mpr
    (Or.inr ⟨hv,disjoint_left.mp w.sep hu⟩)) hr
  exact w.diff (h₁.symm.trans h₂)

include w in
theorem boundary : cutEdges (middle A L) ∩ R = {f,g} := by
  rw [middle,cutEdges_compl]
  ext e
  rw [mem_inter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hc,hr⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hd : s(u,v) ∈ cutEdges A ∨ s(u,v) ∈ cutEdges L := by
        simp only [mem_cutEdges_pair,mem_union] at hc ⊢
        tauto
      exact hd.imp (fun h => w.left.unique h hr) (fun h => w.right.unique h hr)
  intro he
  have aux {e : Sym2 (Fin n)} (he : e ∈ cutEdges A ∨ e ∈ cutEdges L) (hr : e ∈ R) :
      e ∈ cutEdges (A ∪ L) ∧ e ∈ R := by
    have hn : e ∉ betweenEdges A L := fun h => notMem_empty e
      (w.no_between ▸ (mem_inter.mpr ⟨h,hr⟩ : e ∈ betweenEdges A L ∩ R))
    refine ⟨?_,hr⟩
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_cutEdges_pair,mem_union,mem_betweenEdges_pair] at he hn ⊢
      tauto
  rcases he with rfl | rfl
  · exact aux (Or.inl w.left.crossing) w.left.member
  exact aux (Or.inr w.right.crossing) w.right.member

include w in
theorem sides (hR : IsSpanningTree n R) (hcut : cutEdges S ∩ R = {f,g}) :
    S = middle A L ∨ S = A ∪ L := by
  simpa only [middle,compl_compl] using cut_unique hR (hcut.trans w.boundary.symm)

include w in
theorem connected_side (hR : IsSpanningTree n R) (hcut : cutEdges S ∩ R = {f,g})
    (hs : full S R) : S = middle A L := by
  refine (w.sides hR hcut).resolve_right fun he => ?_
  rw [he,full,card_internal_union_inter w.sep R,w.no_between,card_empty,
    card_union_of_disjoint w.sep] at hs
  have h₁ := w.left.connected hR
  have h₂ := w.right.connected hR
  unfold full at h₁ h₂
  omega

include w in
theorem partition (hR : IsSpanningTree n R) (hcut : cutEdges S ∩ R = {f,g}) :
    sector A L ∪ sector L A = cutEdges S := by
  have he : cutEdges S = cutEdges (middle A L) := by
    rcases w.sides hR hcut with h | h
    · rw [h]
    rw [h,middle,cutEdges_compl]
  rw [he,sector,sector,middle_comm L A]
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_union,mem_cutEdges_pair,mem_betweenEdges_pair,mem_middle]
    tauto

include w in
theorem disjoint : Disjoint (sector A L) (sector L A) := by
  refine disjoint_left.mpr fun e h₁ h₂ => ?_
  induction e using Sym2.ind with
  | _ u v =>
    have hu : u ∈ A → u ∉ L := fun ha => disjoint_left.mp w.sep ha
    have hv : v ∈ A → v ∉ L := fun ha => disjoint_left.mp w.sep ha
    simp only [sector,mem_betweenEdges_pair,mem_middle] at h₁ h₂
    tauto

include w in
theorem avoids (hR : IsSpanningTree n R) (hd : full D R)
    (hf : f ∈ internalEdges D) (hg : g ∉ internalEdges D) : Disjoint D L :=
  (w.right.whole hR hd hg).resolve_left fun hs =>
    w.left.touches w.sep (internalEdges_mono hs hf)

include w in
theorem captures (hR : IsSpanningTree n R) (hcut : cutEdges S ∩ R = {f,g})
    (hd : full D R) (hf : f ∈ internalEdges D) (hg : g ∉ internalEdges D) :
    interface D S ⊆ sector A L := by
  have h := w.avoids hR hd hf hg
  intro e he
  have hc := interface_subset D S he
  rw [← w.partition hR hcut] at hc
  rcases mem_union.mp hc with hh | hh
  · exact hh
  obtain ⟨u,hu,v,_,rfl⟩ := (mem_filter.mp hh).2
  exact (disjoint_left.mp h (mem_internalEdges_pair.mp (interface_internal D S he)).2.1 hu).elim

end BridgePair
end RecursiveTSP.Retention
