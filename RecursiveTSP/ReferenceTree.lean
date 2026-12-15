import RecursiveTSP.PartnerCover

/-!
# The two components of a reference tree minus one edge

We use only cut and rank identities after finding the fundamental cut
with the bridge theorem. Full-rank sets are closed under nonempty
intersections. A cut in a tree is determined up to complementation by
the tree edges that it crosses.
-/
noncomputable section
namespace RecursiveTSP.Retention
open Finset TSPGap
variable {n : ℕ} {A B D S : Shore n} {R : Labels n} {f g : Sym2 (Fin n)}

theorem full.nonempty (h : full D R) : D.Nonempty :=
  card_pos.mp (by unfold full at h; omega)

theorem full.inter (ha : full A R) (hb : full B R) (hR : IsSpanningTree n R)
    (hn : (A ∩ B).Nonempty) : full (A ∩ B) R := by
  have h := card_union_add_card_inter (internalEdges A ∩ R) (internalEdges B ∩ R)
  have hi : (internalEdges A ∩ R) ∩ (internalEdges B ∩ R) ⊆ internalEdges (A ∩ B) ∩ R := by
    intro e he
    rcases mem_inter.mp he with ⟨ha,hb⟩
    obtain ⟨ha',hr⟩ := mem_inter.mp ha
    have h1 := mem_internalEdges.mp ha'
    have h2 := mem_internalEdges.mp (mem_inter.mp hb).1
    exact mem_inter.mpr ⟨mem_internalEdges.mpr ⟨h1.1,fun v hv =>
      mem_inter.mpr ⟨h1.2 v hv,h2.2 v hv⟩⟩,hr⟩
  have hu : (internalEdges A ∩ R) ∪ (internalEdges B ∩ R) ⊆ internalEdges (A ∪ B) ∩ R :=
    union_subset (inter_subset_inter_right (internalEdges_mono subset_union_left))
      (inter_subset_inter_right (internalEdges_mono subset_union_right))
  have h₁ := card_internal_inter_add_one_le hR hn
  have h₂ := card_internal_inter_add_one_le hR
    (ha.nonempty.mono (subset_union_left (s₂ := B)))
  have h₃ := card_union_add_card_inter A B
  have := card_le_card hi
  have := card_le_card hu
  unfold full at *
  omega

theorem full.split (h : full D R) (hR : IsSpanningTree n R)
    (ha : (D \ S).Nonempty) (hb : (D ∩ S).Nonempty)
    (hc : (interface D S ∩ R).card ≤ 1) :
    full (D \ S) R ∧ full (D ∩ S) R ∧ (interface D S ∩ R).card = 1 := by
  have hd : Disjoint (D \ S) (D ∩ S) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_inter.mp h₂).2
  have hs := card_internal_union_inter hd R
  rw [sdiff_union_inter] at hs
  have h₁ := card_internal_inter_add_one_le hR ha
  have h₂ := card_internal_inter_add_one_le hR hb
  have h₃ := card_inter_add_card_sdiff D S
  unfold full at *
  unfold interface at *
  omega

theorem interface_internal (D S : Shore n) : interface D S ⊆ internalEdges D := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rcases mem_betweenEdges_pair.mp he with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact mem_internalEdges_pair.mpr
        ⟨fun h => (mem_sdiff.mp ha).2 (h.symm ▸ (mem_inter.mp hb).2),
         (mem_sdiff.mp ha).1,(mem_inter.mp hb).1⟩
    exact mem_internalEdges_pair.mpr
      ⟨fun h => (mem_sdiff.mp hb).2 (h ▸ (mem_inter.mp ha).2),
       (mem_inter.mp ha).1,(mem_sdiff.mp hb).1⟩

theorem interface_eq (D S : Shore n) :
    interface D S = internalEdges D ∩ cutEdges S := by
  refine Subset.antisymm
    (subset_inter (interface_internal D S) (interface_subset D S)) ?_
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have h := mem_internalEdges_pair.mp (mem_inter.mp he).1
    rw [interface,mem_betweenEdges_pair]
    have hc := mem_cutEdges_pair.mp (mem_inter.mp he).2
    simp only [mem_sdiff,mem_inter]
    tauto

/-- If no edge of a connected set crosses S, the entire set is on one side. -/
theorem full.whole (h : full D R) (hR : IsSpanningTree n R)
    (hc : ∀ e ∈ internalEdges D ∩ R, e ∉ cutEdges S) : D ⊆ S ∨ Disjoint D S := by
  by_cases ha : D ⊆ S
  · exact Or.inl ha
  right
  by_contra hd
  have hb : (D ∩ S).Nonempty := nonempty_iff_ne_empty.mpr (mt disjoint_iff_inter_eq_empty.mpr hd)
  have hz : (interface D S ∩ R).card = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem fun e he => hc e (mem_inter.mpr
      ⟨interface_internal D S (mem_inter.mp he).1,(mem_inter.mp he).2⟩)
      (interface_subset D S (mem_inter.mp he).1)
  have he := (h.split hR (sdiff_nonempty.mpr ha) hb (by omega)).2.2
  omega

/-- Tree-edge signatures determine a vertex cut up to its orientation. -/
theorem cut_unique (hR : IsSpanningTree n R)
    (hc : cutEdges A ∩ R = cutEdges B ∩ R) : A = B ∨ A = Bᶜ := by
  have hall (u v : Fin n) : u ∈ symmDiff A B → v ∈ symmDiff A B := by
    intro hu
    by_contra hv
    have ht := tree_cross hR hu hv
    obtain ⟨e,he⟩ := card_pos.mp ht
    induction e using Sym2.ind with
    | _ a b =>
      have hr := (mem_inter.mp he).2
      have hcross := mem_cutEdges_pair.mp (mem_inter.mp he).1
      have h := Finset.ext_iff.mp hc s(a,b)
      simp only [mem_inter,hr,and_true,mem_cutEdges_pair] at h
      simp only [mem_symmDiff] at hcross
      tauto
  by_cases hs : (symmDiff A B).Nonempty
  · obtain ⟨u,hu⟩ := hs
    right
    ext v
    have h := mem_symmDiff.mp (hall u v hu)
    rw [mem_compl]; tauto
  left
  ext v
  have h : v ∉ symmDiff A B := fun hv => hs ⟨v,hv⟩
  rw [mem_symmDiff] at h
  tauto

/-- A component of R after removing f. -/
def Bridge (R : Labels n) (f : Sym2 (Fin n)) (A : Shore n) : Prop :=
  cutEdges A ∩ R = {f}

namespace Bridge

theorem exists_side (hR : IsSpanningTree n R) (hf : f ∈ R) : ∃ A, Bridge R f A := by
  classical
  induction f using Sym2.ind with
  | _ u v =>
    let G := (edgeGraph R).deleteEdges {s(u,v)}
    have hne : u ≠ v := mt Sym2.mk_isDiag_iff.mpr (hR.1 _ hf)
    have hnot : ¬G.Reachable u v :=
      SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp
        (isAcyclic_edgeGraph_of_isSpanningTree hR) (edgeGraph_adj.mpr ⟨hf,hne⟩)
    let A := univ.filter (G.Reachable u)
    have hmem (w : Fin n) : w ∈ A ↔ G.Reachable u w := by simp [A]
    have hu : u ∈ A := (hmem u).mpr (.refl _)
    have hv : v ∉ A := mt (hmem v).mp hnot
    refine ⟨A,?_⟩
    unfold Bridge
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_inter,mem_singleton]
      constructor
      · rintro ⟨hc,hr⟩
        by_contra h
        have hadj : G.Adj a b := SimpleGraph.deleteEdges_adj.mpr
          ⟨edgeGraph_adj.mpr ⟨hr,mt Sym2.mk_isDiag_iff.mpr (hR.1 _ hr)⟩,h⟩
        rcases mem_cutEdges_pair.mp hc with ⟨ha,hb⟩ | ⟨hb,ha⟩
        · exact hb ((hmem b).mpr (((hmem a).mp ha).trans hadj.reachable))
        exact ha ((hmem a).mpr (((hmem b).mp hb).trans hadj.symm.reachable))
      intro he
      rw [he]
      exact ⟨mem_cutEdges_pair.mpr (.inl ⟨hu,hv⟩),hf⟩

theorem edge (h : Bridge R f A) : f ∈ cutEdges A ∩ R := h.symm ▸ mem_singleton_self _

theorem crossing (h : Bridge R f A) : f ∈ cutEdges A := (mem_inter.mp h.edge).1

theorem member (h : Bridge R f A) : f ∈ R := (mem_inter.mp h.edge).2

theorem unique (h : Bridge R f A) (he : g ∈ cutEdges A) (hr : g ∈ R) : g = f :=
  mem_singleton.mp (h ▸ (mem_inter.mpr ⟨he,hr⟩ : g ∈ cutEdges A ∩ R))

theorem flip (h : Bridge R f A) : Bridge R f Aᶜ := by rwa [Bridge,cutEdges_compl]

theorem nonempty (h : Bridge R f A) : A.Nonempty := by
  have hm := h.crossing
  induction f using Sym2.ind with
  | _ u v =>
    rcases mem_cutEdges_pair.mp hm with hh | hh
    · exact ⟨u,hh.1⟩
    exact ⟨v,hh.1⟩

theorem connected (h : Bridge R f A) (hR : IsSpanningTree n R) : full A R := by
  have hfull : full (univ : Shore n) R := by
    have hs : internalEdges (univ : Shore n) ∩ R = R := by
      refine inter_eq_right.mpr fun e he => ?_
      exact mem_internalEdges.mpr ⟨hR.1 e he,fun _ _ => mem_univ _⟩
    have hn := Fin.pos (Classical.choice hR.2.2.nonempty)
    rw [full,hs,card_univ,Fintype.card_fin,hR.2.1]
    omega
  have ha : ((univ : Shore n) \ A).Nonempty := by
    obtain ⟨u,hu⟩ := h.flip.nonempty
    exact ⟨u,mem_sdiff.mpr ⟨mem_univ _,mem_compl.mp hu⟩⟩
  have hb : ((univ : Shore n) ∩ A).Nonempty := by simpa using h.nonempty
  have hc : (interface univ A ∩ R).card ≤ 1 := by
    refine (card_le_card (inter_subset_inter_right (interface_subset _ _))).trans ?_
    rw [show cutEdges A ∩ R = _ from h,card_singleton]
  simpa using (hfull.split hR ha hb hc).2.1

theorem whole (h : Bridge R f A) (hR : IsSpanningTree n R)
    (hd : full D R) (hf : f ∉ internalEdges D) : D ⊆ A ∨ Disjoint D A := by
  refine hd.whole hR fun e he hc => hf ?_
  exact h.unique hc (mem_inter.mp he).2 ▸ (mem_inter.mp he).1

end Bridge
end RecursiveTSP.Retention
