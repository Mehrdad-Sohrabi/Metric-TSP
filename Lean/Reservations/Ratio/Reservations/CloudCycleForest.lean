import Reservations.CloudCycleHalf
import Reservations.CloudKruskalShedRank

/-! # Rank of cables admitted by a sequence of cuts -/
noncomputable section
namespace Reservations.Manuscript.Sparse
open Classical Finset TSPGap RecursiveTSP Paths.Graphic
open SimpleGraph
set_option maxHeartbeats 1300000

variable {n : ℕ} {ι : Type*} [LinearOrder ι] {A S : Finset ι}
  {F : Labels n} {ext : ι → Label n}

def CutSequence (F : Labels n) (A : Finset ι) (ext : ι → Label n) : Prop :=
  ∀ i ∈ A, ∃ f : Fin n → Prop, ∃ u v, ext i = s(u,v) ∧ f u ∧ ¬f v ∧
    (∀ a b, (edgeGraph F).Reachable a b → (f a ↔ f b)) ∧
    ∀ j ∈ A, j < i → ∀ a b, ext j = s(a,b) → (f a ↔ f b)

theorem CutSequence.sub (C : CutSequence F S ext) (h : A ⊆ S) :
    CutSequence F A ext := by
  intro i hi
  obtain ⟨f,u,v,r,x,y,s,g⟩ := C i (h hi)
  exact ⟨f,u,v,r,x,y,s,fun j hj => g j (h hj)⟩

theorem cable_count (C : CutSequence F A ext) (good : F ⊆ TSPGap.edgeFinset n)
    (acy : (edgeGraph F).IsAcyclic) :
    (edgeGraph (F ∪ A.image ext)).IsAcyclic ∧
    F ∪ A.image ext ⊆ TSPGap.edgeFinset n ∧ (F ∪ A.image ext).card = F.card + A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|ne
    · simpa using And.intro acy good
    let i := A.max' ne
    have hi : i ∈ A := A.max'_mem ne
    have pred := erase_ssubset hi
    obtain ⟨g,h,k⟩ := ih _ pred (C.sub pred.1)
    let G := F ∪ (A.erase i).image ext
    obtain ⟨f,u,v,r,x,y,same,prior⟩ := C i hi
    have cut : ¬(edgeGraph G).Reachable u v := by
      intro path
      refine y (Bands.propagate_reachable path f x ?_)
      intro a b ha link
      rcases mem_union.mp (edgeGraph_adj.mp link).1 with l|l
      · exact (same a b (edgeGraph_adj.mpr ⟨l,(edgeGraph_adj.mp link).2⟩).reachable).mp ha
      obtain ⟨j,hj,hj'⟩ := mem_image.mp l
      obtain ⟨neq,hj⟩ := mem_erase.mp hj
      exact (prior j hj (lt_of_le_of_ne (le_max' A j hj) neq) a b hj').mp ha
    have neq : u ≠ v := fun he => y (he ▸ x)
    have fresh : s(u,v) ∉ G := fun he => cut (edgeGraph_adj.mpr ⟨he,neq⟩).reachable
    have eq : F ∪ A.image ext = insert s(u,v) G := by
      unfold G
      rw [←union_insert,←r,←image_insert,insert_erase hi]
    rw [eq]
    have graph : edgeGraph (insert s(u,v) G) = edgeGraph G ⊔ SimpleGraph.edge u v := by
      ext a b
      simp only [edgeGraph_adj,mem_insert,SimpleGraph.sup_adj,SimpleGraph.edge,
        SimpleGraph.fromEdgeSet_adj,Set.mem_singleton_iff]
      tauto
    refine ⟨graph.symm ▸ IsAcyclic.sup_edge_of_not_reachable cut g,
      insert_subset (mem_filter.mpr ⟨mem_univ _,by simpa using neq⟩) h,?_⟩
    rw [card_insert_of_notMem fresh,show G.card = _ from k,add_assoc,card_erase_add_one hi]

theorem cable_rank (C : CutSequence F A ext) (good : F ⊆ TSPGap.edgeFinset n)
    (acy : (edgeGraph F).IsAcyclic) :
    Paths.Graphic.rank F (A.image ext) = (A.card:ℝ) := by
  obtain ⟨a,b,c⟩ := cable_count C good acy
  have left := card_add_numComp_of_isAcyclic good acy
  have right := card_add_numComp_of_isAcyclic b a
  rw [c] at right
  rw [Paths.Graphic.rank]
  have eq : numComp F = numComp (F ∪ A.image ext) + A.card := by omega
  rw [eq,Nat.cast_add]
  ring

end Reservations.Manuscript.Sparse
#print axioms Reservations.Manuscript.Sparse.cable_rank
