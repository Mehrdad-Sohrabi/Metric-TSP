import Reservations.PathAdvanceSeriesLeaf
import Reservations.PathAdvanceSeriesMerge

/-! # An ordinary chord forces a component merger at every layer -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}
variable {I E : Finset (Piece n)} {D : Labels q.final.card} {X Y : Piece n}

theorem tree_restriction (t : Forest T (q.blockEdges J)) (hu : U ∈ I)
    (leaf : q.valence (q.portion T I) U ≤ 1)
    (hv : V ∈ I) (hw : W ∈ I) (uv : (q.indexed T).Adj U V) (uw : (q.indexed T).Adj U W) :
    V = W := by
  rw [q.neighbor_valence (show q.portion T I ⊆ q.blockEdges I from inter_subset_right)] at leaf
  have sub := t.sub.trans (q.block_sub _)
  exact card_le_one.mp leaf V (mem_filter.mpr ⟨hv,restricted_link sub hu hv uv⟩)
    W (mem_filter.mpr ⟨hw,restricted_link sub hu hw uw⟩)

theorem restore_discount (hj : J ∈ q.cyclic) (t : Forest T (q.blockEdges J))
    (keep : q.heavyPool J ⊆ T) (sub : D ⊆ T \ q.heavyPool J)
    (inside : I ⊆ J ∩ q.ordinary) (hu : U ∈ I) (leaf : q.valence (q.portion T I) U ≤ 1)
    (ho : U ∉ E) :
    (clusters (retainedCore (core R.graph J) E) (J \ I.erase U)).card +
      q.valence (q.portion D I) U ≤
    (clusters (retainedCore (core R.graph J) E) (J \ I)).card := by
  obtain ⟨uj,uo⟩ := mem_inter.mp (inside hu)
  have eq : J \ I.erase U = insert U (J \ I) := by
    ext W
    simp only [mem_sdiff,mem_erase,mem_insert]
    by_cases h : W = U
    · subst W; simp [uj]
    simp [h]
  rw [eq]
  let F := retainedCore (core R.graph J) E
  obtain ⟨X,Y,ne,pair⟩ := card_eq_two.mp (q.ordinary_degree (mem_filter.mp hj).1 uj uo)
  have xmem : X ∈ usable R.graph J U := by rw [pair];simp
  have ymem : Y ∈ usable R.graph J U := by rw [pair];simp
  have xm := mem_usable.mp xmem
  have ym := mem_usable.mp ymem
  have ex : F.Adj U X := ⟨xm.2,.inl ho⟩
  have ey : F.Adj U Y := ⟨ym.2,.inl ho⟩
  have ux := q.indexed_mono keep (q.ordinary_link hj uj uo xmem)
  have uy := q.indexed_mono keep (q.ordinary_link hj uj uo ymem)
  have bound : q.valence (q.portion D I) U ≤ 1 :=
    (card_le_card (q.linksAt_mono (inter_subset_inter (sub.trans sdiff_subset) Subset.rfl) U)).trans leaf
  rcases Nat.eq_zero_or_pos (q.valence (q.portion D I) U) with zero | pos
  · rw [zero,add_zero]
    by_cases xi : X ∈ I
    · exact restore_one (mem_sdiff.mpr ⟨ym.1,fun yi => ne (tree_restriction t hu leaf xi yi ux uy)⟩) ey
    exact restore_one (mem_sdiff.mpr ⟨xm.1,xi⟩) ex
  obtain ⟨e,he⟩ := card_pos.mp pos
  obtain ⟨Z,zi,hz,_⟩ := q.linksAt_other
    (show q.portion D I ⊆ q.blockEdges I from inter_subset_right) he
  have d := q.indexed_mono (show q.portion D I ⊆ D from inter_subset_left) hz
  have uz := q.indexed_mono (sub.trans sdiff_subset) d
  have off : Z ∉ usable R.graph J U :=
    fun h => portion_separate sub d (q.ordinary_link hj uj uo h)
  have x : X ∈ J \ I := mem_sdiff.mpr ⟨xm.1,fun xi => off
    ((tree_restriction t hu leaf xi zi ux uz) ▸ xmem)⟩
  have y : Y ∈ J \ I := mem_sdiff.mpr ⟨ym.1,fun yi => off
    ((tree_restriction t hu leaf yi zi uy uz) ▸ ymem)⟩
  have separate := chord_separates (mem_filter.mp hj).2 uj pair (mem_inter.mp (inside zi)).1
    (q.indexed_le (t.sub.trans (q.block_sub _)) uz) off
  have avoid : J \ I ⊆ (J.erase U).erase Z := by
    intro W hw
    obtain ⟨wj,out⟩ := mem_sdiff.mp hw
    exact mem_erase.mpr ⟨fun e => out (e.symm ▸ zi),mem_erase.mpr ⟨fun e => out (e.symm ▸ hu),wj⟩⟩
  have stay : F ≤ R.graph := fun _ _ h => h.1.1
  have lost := restore_two x y ex ey (fun r =>
    separate ((r.mono (remaining_le stay _)).mono (remaining_mono _ avoid)))
  exact (Nat.add_le_add_left bound _).trans lost

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.restore_discount
