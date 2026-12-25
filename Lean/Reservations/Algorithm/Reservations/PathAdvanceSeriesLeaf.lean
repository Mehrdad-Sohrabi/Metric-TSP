import Reservations.PathAdvancePairLayer

/-! # Removing an ordinary leaf of the full tree restricted to ordinary vertices -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}
variable {I : Finset (Piece n)} {D : Labels q.final.card}

theorem portion_leaf (t : Forest T (q.blockEdges J)) (sub : I ⊆ q.final) (live : I.Nonempty) :
    ∃ U ∈ I, q.valence (q.portion T I) U ≤ 1 := by
  have h : Forest (q.portion T I) (q.portion T I) :=
    ⟨Subset.rfl,isAcyclic_of_subset inter_subset_left t.acyclic,rfl⟩
  have count := q.local_graph_count sub h (fun _ _ he => (q.block_mem.mp (mem_inter.mp he).2).2)
    (inter_subset_right.trans (q.block_sub _))
  obtain ⟨U,hu⟩ := live
  have pos : 0 < (clusters (q.indexed (q.portion T I)) I).card :=
    card_pos.mpr ⟨_,mem_image_of_mem _ hu⟩
  by_contra! all
  have low := sum_le_sum (s:=I) (f:=fun _ => 2) (g:=q.valence (q.portion T I))
    fun W hw => show 2 ≤ q.valence (q.portion T I) W from all W hw
  rw [q.valence_sum (show q.portion T I ⊆ q.blockEdges I from inter_subset_right),
    sum_const,smul_eq_mul] at low
  omega

theorem restricted_link (t : T ⊆ q.F) (hu : U ∈ I) (hv : V ∈ I) (h : (q.indexed T).Adj U V) :
    (q.indexed (q.portion T I)).Adj U V := by
  obtain ⟨i,j,rfl,rfl,e⟩ := h
  have label := (edgeGraph_adj.mp e).1
  exact q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨mem_inter.mpr ⟨label,
    q.block_mem.mpr ⟨t label,hu,hv⟩⟩,e.ne⟩)

theorem portion_erase (q : Schedule R R.children) (D : Labels q.final.card) (I : Finset (Piece n))
    (U : Piece n) :
    (q.portion D (I.erase U)).card + q.valence (q.portion D I) U = (q.portion D I).card := by
  have e : q.portion D (I.erase U) = q.portion D I \ q.linksAt (q.portion D I) U := by
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      change s(i,j) ∈ D ∩ q.blockEdges (I.erase U) ↔ _
      simp only [portion,linksAt,mem_sdiff,mem_filter,mem_inter,q.block_mem,
        mem_erase,Sym2.map_mk,Sym2.mem_iff]
      tauto
  rw [e,valence]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

theorem portion_separate (h : D ⊆ T \ H) (adj : (q.indexed D).Adj U V) :
    ¬(q.indexed H).Adj U V := by
  obtain ⟨i,j,rfl,rfl,e⟩ := adj
  exact fun a => (mem_sdiff.mp (h (edgeGraph_adj.mp e).1)).2 (edgeGraph_adj.mp (q.indexed_adj.mp a)).1

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.portion_leaf
#print axioms Reservations.Bands.Region.Schedule.portion_erase
