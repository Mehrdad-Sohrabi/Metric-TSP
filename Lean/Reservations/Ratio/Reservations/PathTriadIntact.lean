import Reservations.PathTriadCuts

/-!
# Intact strings and terminal tests beside an isolate
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3700000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V W X Y Z S : Piece n}
  {H T F : Labels q.final.card} {B : q.BlockTrees}

namespace Triad
theorem far_terminal (g : q.Triad J)
    (ha : A ∈ q.strings J) (hi : q.StringIntact H J A)
    (hu : U ∈ A) (hv : V ∈ q.poles J) (hz : Z ∈ q.poles J) (hne : Z ≠ V)
    (a : Interior R.graph (q.indexed H) J U S V) :
    (remaining (q.indexed H) (J.erase U)).Reachable S Z := by
  have hj := g.rel.1
  have hb := (mem_filter.mp hj).1
  have ho := (mem_inter.mp (component_sub ha hu)).2
  have hs := a.flip.right.1
  by_cases hs' : S ∈ q.terminals J
  · have hl : S ∈ usable R.graph J U := by rw [a.full];simp
    rw [g.distinct hv (pole_of_link hs' (component_sub ha hu) (mem_usable.mp hl).2) hz a.different hne]
  have hs₀ : S ∈ J ∩ q.ordinary :=
    mem_inter.mpr ⟨(mem_erase.mp hs).2,by_contra fun h => hs'
      (mem_sdiff.mpr ⟨(mem_erase.mp hs).2,h⟩)⟩
  have hl : S ∈ usable R.graph J U := by rw [a.full];simp
  have ha' : S ∈ A.erase U := mem_erase.mpr
    ⟨(mem_erase.mp hs).1,component_adj ha hu hs₀ (mem_usable.mp hl).2⟩
  have only_s (Y) (hy : Y ∈ A) (hey : (core R.graph J).Adj U Y) : Y = S := by
    obtain ⟨hy',hy''⟩ := mem_inter.mp (component_sub ha hy)
    have hm : Y ∈ usable R.graph J U := mem_usable.mpr ⟨hy',hey⟩
    rw [a.full,mem_insert,mem_singleton] at hm
    exact hm.resolve_right (fun eq => (mem_sdiff.mp (pole_is_terminal hv)).2 (eq ▸ hy''))
  have hc : connectedOn (core R.graph J) (A.erase U) := by
    refine suppress le_rfl (component_connected ha) ha' ?_
    intro Y hy hey
    rw [only_s _ (mem_erase.mp hy).2 hey]
  obtain ⟨W,hw,hw'⟩ := g.hits ha hz
  have hwne : W ≠ U := by
    rintro rfl
    have hm : Z ∈ usable R.graph J W := mem_usable.mpr ⟨(mem_sdiff.mp (pole_is_terminal hz)).1,hw'⟩
    rw [a.full,mem_insert,mem_singleton] at hm
    exact (mem_sdiff.mp (pole_is_terminal hz)).2 ((hm.resolve_right hne).symm ▸ (mem_inter.mp hs₀).2)
  have sub : A.erase U ⊆ J.erase U := erase_subset_erase _ ((component_sub ha).trans inter_subset_left)
  have hr := hc S ha' _ (mem_erase.mpr ⟨hwne,hw⟩)
  have hz' : Z ∈ J.erase U := mem_erase.mpr ⟨fun eq => (mem_sdiff.mp (pole_is_terminal hz)).2
    (eq.symm ▸ ho),(mem_sdiff.mp (pole_is_terminal hz)).1⟩
  have hadj : (remaining (q.indexed H) (J.erase U)).Adj W Z :=
    ⟨q.intact_adj hj ha hi hw (mem_sdiff.mp (pole_is_terminal hz)).1 hw',sub (mem_erase.mpr ⟨hwne,hw⟩),hz'⟩
  refine Reachable.trans (hr.mono ?_) hadj.reachable
  intro X Y he
  exact ⟨q.intact_adj hj ha hi (mem_erase.mp he.2.1).2 (mem_erase.mp (sub he.2.2)).2 he.1,
    sub he.2.1,sub he.2.2⟩

theorem intact_chordless (g : q.Triad J)
    (hm : 2 ≤ (q.strings J).card) (ha : A ∈ q.strings J) (hi : q.StringIntact H J A)
    (h : H ⊆ q.blockEdges J) (hu : U ∈ A) (hv : V ∈ q.terminals J)
    (a : Interior R.graph (q.indexed H) J U S V) (ta : Testable R.graph (q.indexed H) J U S V) :
    q.neighbors U = usable R.graph J U := by
  have hj := g.rel.1
  have hb := (mem_filter.mp hj).1
  obtain ⟨hu',ho⟩ := mem_inter.mp (component_sub ha hu)
  have hv : V ∈ q.poles J := pole_of_link hv (component_sub ha hu)
    (mem_usable.mp (show V ∈ usable R.graph J U by rw [a.full];simp)).2
  have hz : ∃ Z ∈ q.poles J, Z ≠ V := by
    obtain ⟨Z,hz⟩ := card_pos.mp (show 0 < ((q.poles J).erase V).card by rw [card_erase_of_mem hv,g.two]; decide)
    exact ⟨_,(mem_erase.mp hz).2,(mem_erase.mp hz).1⟩
  obtain ⟨Z,hz,hzv⟩ := hz
  have hf := g.far_terminal ha hi hu hv hz hzv a
  refine Subset.antisymm ?_ (q.usable_neighbors (q.blocks.sub _ hb) _)
  intro X hx
  have hx' := q.witness_neighbors hb hu' ho hx
  have adj := (q.neighbors_mem hx).2
  by_contra hn
  have hh := ta X hx' adj (fun eq => hn (by rw [a.full,eq];simp))
  let C := cluster (q.indexed H) (J.erase U) S
  have hc : C ⊆ (J.erase U).erase X := by
    intro Y hy
    obtain ⟨hy,hy'⟩ := mem_cluster.mp hy
    exact mem_erase.mpr ⟨fun eq => a.separated ((eq ▸ hy').trans hh.symm),hy⟩
  have hz' : Z ∈ C := mem_cluster.mpr ⟨mem_erase.mpr
    ⟨fun eq => (mem_sdiff.mp (pole_is_terminal hz)).2 (eq.symm ▸ ho),(mem_sdiff.mp (pole_is_terminal hz)).1⟩,hf⟩
  have hv' : V ∈ (J.erase U).erase X :=
    mem_erase.mpr ⟨fun eq => hn (by rw [a.full,← eq];simp),a.right.1⟩
  apply chord_separates (mem_filter.mp hj).2 hu' a.full hx' adj hn
  refine Reachable.trans ?_ (g.reach hm ho hz hv (hc hz') hv')
  exact (cluster_connected (q.indexed H) a.flip.right.1 _ (cluster_self _ a.flip.right.1)
    _ hz').mono ((remaining_le (q.indexed_le (h.trans (q.block_sub J))) C).trans
      (remaining_mono _ hc))

theorem exists_intact (g : q.Triad J)
    (h : Forest H (q.heavyPool J)) :
    ∃ A ∈ q.strings J, q.StringIntact H J A := by
  have hj := g.rel
  have hr := g.rank
  have hs := skip_eq_cycles hj h
  rw [skipSlots,ite_eq_left (q.relevant_two hj)] at hs
  have he : (q.skippedStrings H J).card = q.cycles J := by exact_mod_cast hs
  by_contra! hn
  have hsub : q.strings J ⊆ q.skippedStrings H J :=
    fun A ha => mem_filter.mpr ⟨ha,hn A ha⟩
  have := card_le_card hsub
  omega

end Triad

namespace HeavyDirections
variable (D : q.HeavyDirections J H T)
theorem safe_triad (g : q.Triad J)
    (hm : 2 ≤ (q.strings J).card) (ha : A ∈ q.strings J) (hi : q.StringIntact H J A)
    (h : Forest H (q.heavyPool J)) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T) :
    q.StringIntact D.safe J A := by
  intro e he
  have he' := hi he
  obtain ⟨hp,i,hi',hiA⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨hp,?_⟩
  by_cases hb : e ∈ q.insideLinks J
  · exact .inl hb
  have hv := D.external h.sub he' hb
  have hu : D.owner e ∈ A := by
    rcases D.endpoint hi' he' with eq|eq
    · exact eq ▸ hiA
    exact ((mem_sdiff.mp hv).2 (eq ▸ (mem_inter.mp (component_sub ha hiA)).2)).elim
  refine .inr (.inr (or_iff_not_imp_left.mpr fun hfail =>
    or_iff_not_imp_left.mpr fun hn => ?_))
  obtain ⟨Y,hy⟩ := not_not.mp hn
  obtain ⟨_,_,Z,a,ta⟩ := q.options_mem.mp (D.tests_sub _ hy)
  have hz := D.usable_end _ he'
  rw [a.full,mem_insert,mem_singleton] at hz
  have heq := hz.resolve_left (fun eq => hfail (eq.symm ▸ (mem_inter.mp hy).2))
  subst Z
  exact g.intact_chordless hm ha (show q.StringIntact T J A from fun _ he => keeps (hi he)) t.sub hu hv a ta

end HeavyDirections

end Reservations.Bands.Region.Schedule
