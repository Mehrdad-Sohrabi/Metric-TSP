import Reservations.LocalEdit

/-!
# Repairs independent of the reinserted crossing

The acyclic extension on each side is fixed before choosing any of the
seven or nine positions. It cannot add a label within a descendant that
already induces a tree. We retain all original crossing costs so the
premium terms can be charged individually.
-/
noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
variable {n : ℕ} {c : Vec n}

theorem protected_side {T : Finset (Label n)} (hT : IsSpanningTree n T)
    (A : Shore n) (hA : A.Nonempty) (s : ℝ) (hs : Available c s A) :
    ∃ R : Finset (Label n), R ⊆ cheap c s A ∧ R.card ≤ deficit T A ∧
      (∀ Q ⊆ A, InducesTreeOn Q T → ∀ f ∈ R, f ∉ internalEdges Q) ∧
      ∀ a ∈ A, ∀ b ∈ A, (edgeGraph ((internalEdges A ∩ T) ∪ R)).Reachable a b := by
  classical
  let O := internalEdges A ∩ T
  let E := O ∪ cheap c s A
  have hO : O ⊆ internalEdges A := inter_subset_left
  have hE : E ⊆ internalEdges A := union_subset hO (filter_subset _ _)
  have hoc : (edgeGraph O).IsAcyclic :=
    isAcyclic_of_subset inter_subset_right (isAcyclic_edgeGraph_of_isSpanningTree hT)
  obtain ⟨F,hOF,hFE,hac,hreach⟩ :=
    SimpleGraph.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic
      (edgeGraph_mono (show O ⊆ E from subset_union_left)) hoc
  have hIF : O ⊆ F.edgeFinset := by
    have h := SimpleGraph.edgeFinset_mono hOF
    rwa [edgeFinset_edgeGraph (hO.trans (internalEdges_subset_edgeFinset _))] at h
  have hFI : F.edgeFinset ⊆ E := by
    have h := SimpleGraph.edgeFinset_mono hFE
    rwa [edgeFinset_edgeGraph (hE.trans (internalEdges_subset_edgeFinset _))] at h
  have hc : (edgeGraph T).Connected := hT.2.2
  have hg : (edgeGraph T ⊔ F).Connected := hc.mono le_sup_left
  obtain ⟨W,hFW,_,htree⟩ := hg.exists_isTree_le_of_le_of_isAcyclic le_sup_right hac
  have hw : IsSpanningTree n W.edgeFinset := by
    refine ⟨fun _ h => SimpleGraph.not_isDiag_of_mem_edgeFinset h, ?_, ?_⟩
    · have h := htree.card_edgeFinset
      rw [Fintype.card_fin] at h
      omega
    · rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
      exact htree.connected
  have hsize : F.edgeFinset.card + 1 ≤ A.card :=
    (Nat.add_le_add_right (card_le_card (show F.edgeFinset ⊆ internalEdges A ∩ W.edgeFinset
      from subset_inter (hFI.trans hE) (SimpleGraph.edgeFinset_mono hFW))) 1).trans
        (card_internal_inter_add_one_le hw hA)
  refine ⟨F.edgeFinset \ O, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨hf,ho⟩ := mem_sdiff.mp he
    exact (mem_union.mp (hFI hf)).resolve_left ho
  · rw [card_sdiff_of_subset hIF]
    change #F.edgeFinset - #O ≤ #A - 1 - #O
    omega
  · intro Q hq ht f hf hi
    have hqcard := (inducesTreeOn_iff_card hT Q).mp ht
    have hqne : Q.Nonempty := card_pos.mp (by omega)
    have hb := card_internal_inter_add_one_le hw hqne
    obtain ⟨hf,hn⟩ := mem_sdiff.mp hf
    have hle : (internalEdges Q ∩ T) ⊆ (internalEdges Q ∩ W.edgeFinset) := by
      intro g hg
      obtain ⟨hi,ht⟩ := mem_inter.mp hg
      exact mem_inter.mpr ⟨hi,SimpleGraph.edgeFinset_mono hFW
        (hIF (mem_inter.mpr ⟨internalEdges_mono hq hi,ht⟩))⟩
    have eq := eq_of_subset_of_card_le hle (by omega)
    have hfin : f ∈ internalEdges Q ∩ W.edgeFinset :=
      mem_inter.mpr ⟨hi,SimpleGraph.edgeFinset_mono hFW hf⟩
    rw [← eq] at hfin
    exact hn (mem_inter.mpr ⟨internalEdges_mono hq hi,(mem_inter.mp hfin).2⟩)
  · intro a ha b hb
    have hh : O ∪ (F.edgeFinset \ O) = F.edgeFinset := by
      rw [union_comm, sdiff_union_of_subset hIF]
    change (edgeGraph (O ∪ (F.edgeFinset \ O))).Reachable a b
    rw [hh, edgeGraph, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet, hreach]
    exact (hs a ha b hb).mono (edgeGraph_mono subset_union_right)


structure Panel (G : Edges n) (W : Finset (Label n)) (P U : Shore n)
    (c : Vec n) (s ρ : ℝ) (k : ℕ) where
  L : Finset (Label n)
  A : Edges n
  base : Spans G P
  sub : L.val ≤ G
  rem : ∀ f ∈ L, f ∈ inner P U
  free : ∀ f ∈ G - L.val, f ∉ inner P U
  repair : ∀ f ∈ A, f ∈ internalEdges P ∧ f ∉ inner P U
  guard : ∀ Q ⊆ P, (Q ⊆ U ∨ Disjoint Q U) → InducesTreeOn Q W →
    ∀ f ∈ A, f ∉ internalEdges Q
  connect : ∀ e ∈ inner P U, Spans (G - L.val + A + {e}) P
  positive : L.Nonempty
  price : cost c A ≤ ((L.card : ℝ)-1)*s + s*ρ*k
  unit : L.card = 1 → A = 0 ∧ k = 0
  floor : ∀ f ∈ L, s ≤ c f

end Reservations.Exterior.Exchange
namespace Reservations.Exterior.Trees.Candidate
open Finset TSPGap Exchange RecursiveTSP.Pricing
variable {n : ℕ} {c x : Vec (n+1)} (d : Candidate c x)

theorem panel_exists (T : Sample n) (i j : RootLabel n)
    (ht : InducesTreeOn d.P T.val) :
    Nonempty (Panel (sampled T i j) (firstAttachment T i)
      (d.P.image Fin.castSucc) (d.U.image Fin.castSucc) c d.s d.ρ
      (deficit T.val (d.P \ d.U))) := by
  let P := d.P.image Fin.castSucc
  let U := d.U.image Fin.castSucc
  let W := firstAttachment T i
  have hW : InducesTreeOn P W := attached_induces T i d.P ht
  have hsubset : U ⊆ P := image_subset_image d.sub
  have hdiff : P \ U = (d.P \ d.U).image Fin.castSucc :=
    (image_sdiff d.P d.U (Fin.castSucc_injective n)).symm
  have hleft : U.Nonempty := d.left.image Fin.castSucc
  have hright : (P \ U).Nonempty := hdiff.symm ▸ (d.right.image Fin.castSucc)
  have hhigh : Available c ((1+d.ρ)*d.s) (P \ U) := by rw [hdiff]; exact d.high
  let L := inner P U ∩ W
  let K := W \ L
  have hsplit : K.val + L.val = W.val := by
    have hs : K.disjUnion L (show Disjoint K L from disjoint_sdiff_self_left) = W := by
      rw [disjUnion_eq_union]
      exact sdiff_union_of_subset inter_subset_right
    exact congrArg Finset.val hs
  have hall : sampled T i j = K.val + {j.val} + L.val := by
    rw [← attached_eq, add_right_comm K.val, hsplit]
  have hremain : sampled T i j - L.val = K.val + {j.val} := by
    rw [hall, add_tsub_cancel_right]
  obtain ⟨A,ha,hca,hga,hra⟩ := protected_side hW.1 U hleft d.s d.low
  obtain ⟨B,hb,hcb,hgb,hrb⟩ := protected_side hW.1 (P \ U) hright _ hhigh
  have hcount : L.card = deficit W U + deficit W (P \ U) + 1 :=
    crossing_count hW hsubset hleft hright
  have hdef : deficit W (P \ U) = deficit T.val (d.P \ d.U) := by
    rw [hdiff]
    exact attached_deficit T i _
  refine ⟨⟨L,A.val+B.val,sampled_spans T i j d.P ht,?_,?_,?_,?_,?_,?_,card_pos.mp (by omega),?_,?_,?_⟩⟩
  · rw [hall]
    exact le_add_self
  · exact fun f hf => (mem_inter.mp hf).1
  · rw [hremain]
    intro f hf hi
    rcases Multiset.mem_add.mp hf with hk | hj
    · obtain ⟨hw,hnot⟩ := mem_sdiff.mp (mem_val.mp hk)
      exact hnot (mem_inter.mpr ⟨hi,hw⟩)
    · obtain rfl := Multiset.mem_singleton.mp hj
      exact root_outside d.P j (mem_inter.mp hi).2
  · intro f hf
    rcases Multiset.mem_add.mp hf with h | h
    · have hin := (mem_filter.mp (ha (mem_val.mp h))).1
      exact ⟨internalEdges_mono hsubset hin,
        fun h' => side_no_cross (.inl Subset.rfl) hin (mem_inter.mp h').1⟩
    · have hin := (mem_filter.mp (hb (mem_val.mp h))).1
      exact ⟨internalEdges_mono sdiff_subset hin,
        fun h' => side_no_cross (.inr disjoint_sdiff_self_left) hin (mem_inter.mp h').1⟩
  · intro Q hq hside ht' f hf hi
    rcases hside with hleft|hright
    · rcases Multiset.mem_add.mp hf with h|h
      · exact hga Q hleft ht' f (mem_val.mp h) hi
      · exact disjoint_left.mp (disjoint_internalEdges disjoint_sdiff_self_right)
          (internalEdges_mono hleft hi) (mem_filter.mp (hb (mem_val.mp h))).1
    · have hsub : Q ⊆ P \ U := fun a ha =>
        mem_sdiff.mpr ⟨hq ha,fun hu => disjoint_left.mp hright ha hu⟩
      rcases Multiset.mem_add.mp hf with h|h
      · exact disjoint_left.mp (disjoint_internalEdges disjoint_sdiff_self_right)
          (mem_filter.mp (ha (mem_val.mp h))).1 (internalEdges_mono hsub hi)
      · exact hgb Q hsub ht' f (mem_val.mp h) hi
  · intro e hei
    rw [hremain]
    let G := K.val + {j.val} + (A.val + B.val) + {e}
    have keep (f) (hf : f ∈ W) (hn : f ∉ inner P U) : f ∈ G := by
      have hk : f ∈ K := mem_sdiff.mpr ⟨hf,fun hl => hn (mem_inter.mp hl).1⟩
      simp [G,hk]
    have sa : Spans G U := by
      refine retained_side _ hsubset (.inl Subset.rfl) ha hra keep ?_
      intro f hf; simp [G,hf]
    have sb : Spans G (P \ U) := by
      refine retained_side _ sdiff_subset (.inr disjoint_sdiff_self_left) hb hrb keep ?_
      intro f hf; simp [G,hf]
    exact join_sides hsubset hei (by simp) sa sb
  · have hcostA := (repair_cost ha).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hca) d.base)
    have hs : 0 ≤ (1+d.ρ)*d.s := mul_nonneg (add_nonneg zero_le_one d.extra) d.base
    have hcostB := (repair_cost hb).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcb) hs)
    rw [cost_add,hcount,← hdef]
    push_cast
    linarith only [hcostA,hcostB]
  · intro h
    have heA : A = ∅ := card_eq_zero.mp (by omega)
    have heB : B = ∅ := card_eq_zero.mp (by omega)
    exact ⟨by simp [heA,heB],by omega⟩
  · exact fun f hf => d.floor f (mem_inter.mp hf).1

end Reservations.Exterior.Trees.Candidate
