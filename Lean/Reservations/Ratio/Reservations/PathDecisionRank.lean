import Reservations.PathSelectedEdits

/-!
# Section 6.4, recovering the forest credit in each edited component

The extra unmarked links are injected into edited components, even
when the block tree has cut vertices. Each edited component contributes
a genuine unmarked incident label to the carrier count.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.RegionalDirections
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {B : q.BlockTrees} {T : Labels q.final.card}
  (A : RegionalDirections B T) (G : Edges n)
  (H : Finset (Piece n) → Labels q.final.card) (D : Labels q.final.card)

theorem count_extra
    (change : ∀ J ∈ q.blocks.blocks, (H J \ D).Nonempty → (J ∩ A.edits G).Nonempty)
    (single : ∀ J ∈ q.blocks.blocks, (H J \ D).card ≤ 1) :
    ∃ source : Label q.final.card → Finset (Piece n),
      (∀ e ∈ q.blocks.blocks.biUnion H \ D, source e ∈ A.touched G) ∧
      Set.InjOn source ↑(q.blocks.blocks.biUnion H \ D) := by
  have h : ∀ e ∈ q.blocks.blocks.biUnion H \ D,
      ∃ J U, J ∈ q.blocks.blocks ∧ e ∈ H J \ D ∧ U ∈ J ∩ A.edits G := by
    intro e he
    obtain ⟨hm,hn⟩ := mem_sdiff.mp he
    obtain ⟨J,hj,he⟩ := mem_biUnion.mp hm
    have hd := mem_sdiff.mpr ⟨he,hn⟩
    obtain ⟨U,hu⟩ := change J hj ⟨_,hd⟩
    exact ⟨J,U,hj,hd,hu⟩
  choose! J U h using h
  refine ⟨fun e => cluster R.graph q.final (U e),fun e he => ?_,?_⟩
  · have hu := A.edits_sub G (mem_inter.mp (h e he).2.2).2
    exact mem_image_of_mem _ (mem_inter.mpr ⟨q.ordinary_final (A.blocked_info G hu).1,hu⟩)
  intro e he f hf eq
  obtain ⟨hj,ha,hu⟩ := h e he
  obtain ⟨hk,hb,hv⟩ := h f hf
  have h₁ := A.selects_once G (mem_inter.mp hu).2 (mem_inter.mp hv).2 eq
  have h₂ := q.ordinary_unique hj hk (mem_inter.mp hu).1
    (h₁.symm ▸ (mem_inter.mp hv).1)
    (A.blocked_info G (A.edits_sub G (mem_inter.mp hu).2)).1
  rw [← h₂] at hb
  exact card_le_one.mp (single _ hj) e ha f hb

theorem count_covered (hs : ∀ J ∈ q.blocks.blocks, H J ⊆ q.blockEdges J)
    (active : ∀ J ∈ q.blocks.blocks, (J ∩ A.edits G).Nonempty → (H J).Nonempty)
    (l : Label q.final.card → Label n)
    (hl : ∀ e ∈ q.blocks.blocks.biUnion H, l e ∈ labels q.U e)
    {U} (hu : U ∈ A.blockedSites G) :
    ∃ V ∈ cluster R.graph q.final U, 0 < crossings V (copies (q.blocks.blocks.biUnion H) l) := by
  obtain ⟨V,hv,heq⟩ := A.covered G hu
  obtain ⟨J,hc,hvj⟩ := q.ordinary_block (A.blocked_info G (A.edits_sub G hv)).1
  have hj := (mem_filter.mp hc).1
  obtain ⟨e,he⟩ := active J hj ⟨_,mem_inter.mpr ⟨hvj,hv⟩⟩
  induction e using Sym2.ind with
  | _ i j =>
    have h := q.block_mem.mp (hs J hj he)
    have hm := mem_biUnion.mpr ⟨J,hj,he⟩
    rw [heq,q.joined_block hj hvj h.2.1]
    refine ⟨_,cluster_self _ (q.U_mem i),?_⟩
    have hb := Route.incident (q.adjacency_apart _ _ h.1) (hl _ hm)
    have hmem : l s(i,j) ∈ copies (q.blocks.blocks.biUnion H) l :=
      mem_copies.mpr ⟨_,hm,rfl⟩
    apply Nat.pos_of_ne_zero
    intro hz
    have hn : (copies (q.blocks.blocks.biUnion H) l).filter (fun e => e ∈ cutEdges (q.U i)) = 0 :=
      Multiset.card_eq_zero.mp hz
    have hi := Multiset.mem_filter.mpr ⟨hmem,hb⟩
    rw [hn] at hi
    simp at hi

end Reservations.Bands.Region.Schedule.RegionalDirections
