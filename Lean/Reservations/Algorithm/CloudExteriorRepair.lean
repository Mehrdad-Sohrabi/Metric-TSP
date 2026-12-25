import CloudExteriorForest
import CloudExteriorRoots
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Realizing the two protected repairs by a fixed forest computation.
The second root edge cannot occur in the two internal edge sets. -/
namespace Reservations.Exterior.Code
open Finset TSPGap RecursiveTSP.Pricing Trees Exchange Paper.Flex Paper.Cable Paper.SmallCut
open MetricTSP (edgePairs edgeVec)
set_option maxHeartbeats 1030000
set_option maxRecDepth 7700
variable {n : ℕ} {c : Vec n}

theorem protected_extension {T : Finset (Label n)} (hT : IsSpanningTree n T)
    (A : Shore n) (hA : A.Nonempty) (s : ℝ) (hs : Available c s A)
    {Y Z : List Pair} (init : Marks (internalEdges A ∩ T) Y)
    (budget : Marks (Exchange.cheap c s A) Z) :
    ∃ R : Finset (Label n), Ordered R.val (patch n Y Z) ∧ R ⊆ Exchange.cheap c s A ∧ R.card ≤ deficit T A ∧
      (∀ Q ⊆ A, InducesTreeOn Q T → ∀ f ∈ R, f ∉ internalEdges Q) ∧
      ∀ a ∈ A, ∀ b ∈ A, (edgeGraph ((internalEdges A ∩ T) ∪ R)).Reachable a b := by
  classical
  let O := internalEdges A ∩ T
  let E := O ∪ Exchange.cheap c s A
  have hO : O ⊆ internalEdges A := inter_subset_left
  have hE : E ⊆ internalEdges A := union_subset hO (filter_subset _ _)
  have hoc : (edgeGraph O).IsAcyclic :=
    isAcyclic_of_subset inter_subset_right (isAcyclic_edgeGraph_of_isSpanningTree hT)
  have wf := hE.trans (internalEdges_subset_edgeFinset _)
  obtain ⟨S,hS,old,repair⟩ := patch_spec wf hoc init budget
  let F := edgeGraph S
  have eqf : F.edgeFinset = S := edgeFinset_edgeGraph (hS.sub.trans wf)
  have hac : F.IsAcyclic := hS.acyclic
  have hreach : F.Reachable = (edgeGraph E).Reachable := hS.reach
  have hIF : O ⊆ F.edgeFinset := eqf.symm ▸ old
  have hFI : F.edgeFinset ⊆ E := eqf.symm ▸ hS.sub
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
  refine ⟨F.edgeFinset \ O, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eqf]
    exact repair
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


def existing (A : Cell) (L : List Pair) (e : Pair) :=
  inside A e && L.contains e

def modest (n : ℕ) (cs : List ℚ) (A : Cell) (s : ℚ) (e : Pair) :=
  inside A e && decide (entry n cs e ≤ s)

def sideRepair (n : ℕ) (cs : List ℚ) (A : Cell) (s : ℚ) (L : List Pair) :=
  patch (n+1) ((edgePairs (n+1)).filter (existing A L))
    ((edgePairs (n+1)).filter (modest n cs A s))

variable {T : Sample n} {i j : RootLabel n} {A : Cell} {L : List Pair} {cs : List ℚ}
  {P : Shore n} {price : Vec (n+1)} {s : ℚ}

theorem old_iff (data : Ordered (sampled T i j) L) (ha : members (n+1) A = P.image Fin.castSucc) :
    Renders (existing A L) (internalEdges (P.image Fin.castSucc) ∩ firstAttachment T i) := by
  intro e
  rw [existing,Bool.and_eq_true,inside_renders (n+1),ha,mem_inter,
    List.contains_iff_mem,data.member]
  apply and_congr_right
  intro he
  simp only [(code_injective (n+1)).eq_iff,exists_eq_right,←attached_eq,
    Multiset.mem_add,Multiset.mem_singleton,mem_val]
  exact or_iff_left (fun eq => root_outside P j (eq ▸ he))

theorem modest_iff (costs : edgeVec (n+1) cs = price)
    (ha : members (n+1) A = P.image Fin.castSucc) :
    Renders (modest n cs A s) (Exchange.cheap price s (P.image Fin.castSucc)) := by
  intro e
  rw [modest,Bool.and_eq_true,inside_renders (n+1),ha,Exchange.cheap,mem_filter,
    decide_eq_true_eq,←Rat.cast_le (K:=ℝ),entry_real,costs]

theorem side_spec (data : Ordered (sampled T i j) L) (costs : edgeVec (n+1) cs = price)
    (ha : members (n+1) A = P.image Fin.castSucc) (ne : (P.image Fin.castSucc).Nonempty)
    (ok : Available price s (P.image Fin.castSucc)) :
    ∃ R : Finset (Label (n+1)), Ordered R.val (sideRepair n cs A s L) ∧
      R ⊆ Exchange.cheap price s (P.image Fin.castSucc) ∧
      R.card ≤ deficit (firstAttachment T i) (P.image Fin.castSucc) ∧
      (∀ Q ⊆ P.image Fin.castSucc, InducesTreeOn Q (firstAttachment T i) → ∀ f ∈ R, f ∉ internalEdges Q) ∧
      ∀ a ∈ P.image Fin.castSucc, ∀ b ∈ P.image Fin.castSucc,
        (edgeGraph ((internalEdges (P.image Fin.castSucc) ∩ firstAttachment T i) ∪ R)).Reachable a b := by
  apply protected_extension (attached_tree T i) _ ne _ ok
  · exact render_marks (old_iff data ha)
      (fun e he => (attached_tree T i).1 _ (mem_inter.mp he).2)
  exact render_marks (modest_iff costs ha)
    (fun e he => (mem_internalEdges.mp (mem_filter.mp he).1).1)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.side_spec
