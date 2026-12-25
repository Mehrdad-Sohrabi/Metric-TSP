import Reservations.PathAdvanceSeriesRestore

/-! # Discounted chords with surviving heavy cycles

Only tethers between ordinary vertices are needed during leaf removal.
An interior-first basis keeps all these tethers, even when the basis
omits some heavy terminal edges. -/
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

private theorem restore_inside (hj : J ∈ q.cyclic) (t : Forest T (q.blockEdges J))
    (keep : q.insideLinks J ⊆ H) (exts : H ⊆ T) (sub : D ⊆ T \ H)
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
  have edge {V} (h : V ∈ I) (e : (core R.graph J).Adj U V) : (q.indexed H).Adj U V := by
    have a : (remaining (q.indexed (q.insideLinks J)) (J ∩ q.ordinary)).Adj U V := by
      rw [q.inside_graph hj]
      exact ⟨e,inside hu,inside h⟩
    exact q.indexed_mono keep a.1
  have ux (h : X ∈ I) := q.indexed_mono exts (edge h xm.2)
  have uy (h : Y ∈ I) := q.indexed_mono exts (edge h ym.2)
  have bound : q.valence (q.portion D I) U ≤ 1 :=
    (card_le_card (q.linksAt_mono (inter_subset_inter (sub.trans sdiff_subset) Subset.rfl) U)).trans leaf
  rcases Nat.eq_zero_or_pos (q.valence (q.portion D I) U) with zero | pos
  · rw [zero,add_zero]
    by_cases xi : X ∈ I
    · exact restore_one (mem_sdiff.mpr ⟨ym.1,fun yi => ne (tree_restriction t hu leaf xi yi (ux xi) (uy yi))⟩) ey
    exact restore_one (mem_sdiff.mpr ⟨xm.1,xi⟩) ex
  obtain ⟨e,he⟩ := card_pos.mp pos
  obtain ⟨Z,zi,hz,_⟩ := q.linksAt_other
    (show q.portion D I ⊆ q.blockEdges I from inter_subset_right) he
  have d := q.indexed_mono (show q.portion D I ⊆ D from inter_subset_left) hz
  have uz := q.indexed_mono (sub.trans sdiff_subset) d
  have off : Z ∉ usable R.graph J U :=
    fun h => portion_separate sub d (edge zi (mem_usable.mp h).2)
  have x : X ∈ J \ I := mem_sdiff.mpr ⟨xm.1,fun xi => off
    ((tree_restriction t hu leaf xi zi (ux xi) uz) ▸ xmem)⟩
  have y : Y ∈ J \ I := mem_sdiff.mpr ⟨ym.1,fun yi => off
    ((tree_restriction t hu leaf yi zi (uy yi) uz) ▸ ymem)⟩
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

private theorem restore_basis_count (hj : J ∈ q.cyclic) (t : Forest T (q.blockEdges J))
    (keep : q.insideLinks J ⊆ H) (exts : H ⊆ T) (sub : D ⊆ T \ H)
    (skip : E ⊆ q.terminals J) (inside : I ⊆ J ∩ q.ordinary) :
    (clusters (retainedCore (core R.graph J) E) J).card + (q.portion D I).card ≤
    (clusters (retainedCore (core R.graph J) E) (J \ I)).card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|live
    · have null : q.portion D ∅ = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        induction e using Sym2.ind with
        | _ i j => exact notMem_empty _ (q.block_mem.mp (mem_inter.mp he).2).2.1
      rw [null,card_empty,add_zero,sdiff_empty]
    have fin := (inside.trans inter_subset_left).trans (q.blocks.sub _ (mem_filter.mp hj).1)
    obtain ⟨U,hu,leaf⟩ := portion_leaf t fin live
    have not_u : U ∉ E := fun h => (mem_sdiff.mp (skip h)).2 (mem_inter.mp (inside hu)).2
    have step := restore_inside hj t keep exts sub inside hu leaf not_u
    have prior := ih _ (erase_ssubset hu) ((erase_subset U I).trans inside)
    rw [←portion_erase q D I U,←add_assoc]
    exact (Nat.add_le_add_right prior _).trans step

namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)

theorem basis_count (hs : S.Ordinary) (hj : q.relevant J) (first : q.First (B.heavy J) J)
    (E : Finset (Piece n)) (skip : E ⊆ q.terminals J) :
    (clusters (retainedCore (core R.graph J) E) J).card + (P.discounted J).card ≤
    (clusters (retainedCore (core R.graph J) E) (q.terminals J)).card := by
  have hb := (mem_filter.mp hj.1).1
  have t := q.portion_forest ⟨P.search.sub,P.search.forest,P.search.complete⟩ hb
  have fixed := B.fixed_on (show B.fixed ⊆ P.tree from subset_union_left.trans P.contains) hb
  have keep := q.no_internal_cycle hj first
  have sub := P.discount_in hb
  have all : q.portion (P.discounted J) (J ∩ q.ordinary) = P.discounted J := by
    refine inter_eq_left.mpr fun e he => ?_
    have hh := mem_inter.mp he
    have good := mem_filter.mp hh.2
    exact mem_filter.mpr ⟨good.1,fun i hi => mem_inter.mpr
      ⟨good.2 i hi,P.discount_ordinary hs hh.1 i hi⟩⟩
  have away : J \ (J ∩ q.ordinary) = q.terminals J := by
    ext U
    simp only [terminals,mem_inter,mem_sdiff]
    tauto
  have count := restore_basis_count hj.1 t keep fixed sub
    skip
    (show J ∩ q.ordinary ⊆ J ∩ q.ordinary from Subset.rfl)
  rw [all,away] at count
  exact count

theorem basis_clusters (hs : S.Ordinary) (hj : q.relevant J) (first : q.First (B.heavy J) J)
    (o : q.Orientation (B.heavy J) J) (w : ℝ) :
    (clusters (q.indexed (B.heavy J ∪ o.edges w)) J).card + (P.discounted J).card ≤
    (clusters (retainedCore (core R.graph J) (q.uncounted J w)) (q.terminals J)).card := by
  have count := P.basis_count hs hj first (q.uncounted J w) sdiff_subset
  exact (Nat.add_le_add_right (retained_count (o.retained first.1 hj.1 w)) _).trans count

theorem full_discount_count (hs : S.Ordinary) (hj : q.relevant J)
    (first : q.First (B.heavy J) J) :
    1 + (P.discounted J).card ≤ (clusters (core R.graph J) (q.terminals J)).card := by
  have count := P.basis_count hs hj first ∅ (empty_subset _)
  have eqCore : retainedCore (core R.graph J) ∅ = core R.graph J := by
    ext a b
    exact ⟨fun h => h.1,fun h => ⟨h,.inl (notMem_empty _)⟩⟩
  rw [eqCore] at count
  obtain ⟨v,hv⟩ := hj.2.1
  have pos : 0 < (clusters (core R.graph J) J).card :=
    card_pos.mpr ⟨_,mem_image_of_mem _ (mem_inter.mp hv).1⟩
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.basis_clusters
#print axioms Reservations.Bands.Region.Schedule.PriceRun.full_discount_count
