import Reservations.PathTodayPoles


/-!
# §6.7. Ordinary vertices on parallel strings beside several isolates

These are the confinement and terminal tests used in the two-pole proof.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 3700000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V W X Y Z S : Piece n}
  {H T F : Labels q.final.card}

section
variable (q)
theorem pole_intact_adj (hj : J ∈ q.cyclic) (ha : A ∈ q.strings J) (hi : q.StringIntact H J A)
    (hu : U ∈ A) (hv : V ∈ J) (he : (core R.graph J).Adj U V) :
    (q.indexed H).Adj U V := by
  obtain ⟨hu',ho⟩ := mem_inter.mp (component_sub ha hu)
  have h := q.ordinary_link hj hu' ho (mem_usable.mpr ⟨hv,he⟩)
  obtain ⟨i,j,rfl,rfl,h⟩ := h
  exact q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨hi (mem_filter.mpr
    ⟨(edgeGraph_adj.mp h).1,i,Sym2.mem_iff.mpr (.inl rfl),hu⟩),h.ne⟩)

end

namespace TwoPoles
theorem confined (g : q.TwoPoles J) (hm : 2 ≤ (q.strings J).card) (ha : A ∈ q.strings J) (hu : U ∈ A)
    (hx : X ∈ q.neighbors U) : X ∈ A ∪ q.twoTerminals J := by
  have hj := g.rel
  have hb := (mem_filter.mp hj.1).1
  have hc := (mem_filter.mp hj.1).2
  obtain ⟨hu',ho⟩ := mem_inter.mp (component_sub ha hu)
  have hx' := q.witness_neighbors hb hu' ho hx
  by_contra hn
  have hw (Y) (hy : Y ∈ usable R.graph J U) : Y ∈ A ∪ q.twoTerminals J := by
    obtain ⟨hy,hadj⟩ := mem_usable.mp hy
    by_cases hy' : Y ∈ q.ordinary
    · exact mem_union_left _ (component_adj ha hu (mem_inter.mpr ⟨hy,hy'⟩) hadj)
    exact mem_union_right _ (twoTerminals_of_link (mem_sdiff.mpr ⟨hy,hy'⟩) (component_sub ha hu) hadj)
  obtain ⟨V,hv⟩ := card_pos.mp (show 0 < (q.twoTerminals J).card by rw [g.two];decide)
  have avoid (Y) (hy : Y ∈ A ∪ q.twoTerminals J) (h : Y ∈ J.erase U) :
      Y ∈ (J.erase U).erase X := mem_erase.mpr ⟨fun eq => hn (eq ▸ hy),h⟩
  have terminal (Y) (hy : Y ∈ q.twoTerminals J) : Y ∈ (J.erase U).erase X :=
    avoid Y (mem_union_right _ hy) (mem_erase.mpr
      ⟨fun eq => (mem_sdiff.mp (mem_twoTerminals hy)).2 (eq.symm ▸ ho),(mem_sdiff.mp (mem_twoTerminals hy)).1⟩)
  let M := remaining R.graph ((J.erase U).erase X)
  have conn (Y) (hy : Y ∈ usable R.graph J U) : M.Reachable V Y := by
    have hy' := mem_usable.mp hy
    have hr := hc.core_biconnected.erase U hu' V (mem_erase.mp (terminal _ hv)).2
      Y (mem_erase.mpr ⟨hy'.2.1.ne.symm,hy'.1⟩)
    refine propagate_reachable hr (fun Z => Z ∈ A ∪ q.twoTerminals J → M.Reachable V Z)
      (fun _ => .refl _) ?_ (hw _ hy)
    intro P Q ih he hQ
    rcases mem_union.mp hQ with hqa|hqt
    · have hP : P ∈ A ∪ q.twoTerminals J := by
        have hp := (mem_erase.mp he.2.1).2
        by_cases hop : P ∈ q.ordinary
        · exact mem_union_left _ (component_adj ha hqa (mem_inter.mpr ⟨hp,hop⟩) he.1.symm)
        exact mem_union_right _ (twoTerminals_of_link (mem_sdiff.mpr ⟨hp,hop⟩) (component_sub ha hqa) he.1.symm)
      exact (ih hP).trans (Adj.reachable (show M.Adj P Q from
        ⟨he.1.1,avoid _ hP he.2.1,avoid _ hQ he.2.2⟩))
    exact g.reach hm ho hv hqt (terminal _ hv) (terminal _ hqt)
  obtain ⟨Y,Z,_,he⟩ := card_eq_two.mp (q.ordinary_degree hb hu' ho)
  apply chord_separates hc hu' he hx' (q.neighbors_mem hx).2 (fun h => hn (hw X h))
  exact (conn Y (by rw [he];simp)).symm.trans (conn Z (by rw [he];simp))

theorem far_terminal (g : q.TwoPoles J)
    (ha : A ∈ q.strings J) (hi : q.StringIntact H J A)
    (hu : U ∈ A) (hv : V ∈ q.twoTerminals J) (hz : Z ∈ q.twoTerminals J) (hne : Z ≠ V)
    (a : Interior R.graph (q.indexed H) J U S V) :
    (remaining (q.indexed H) (J.erase U)).Reachable S Z := by
  have hj := g.rel.1
  have hb := (mem_filter.mp hj).1
  have ho := (mem_inter.mp (component_sub ha hu)).2
  have hs := a.flip.right.1
  by_cases hs' : S ∈ q.terminals J
  · have hl : S ∈ usable R.graph J U := by rw [a.full];simp
    rw [g.distinct hv (twoTerminals_of_link hs' (component_sub ha hu) (mem_usable.mp hl).2) hz a.different hne]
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
    exact hm.resolve_right (fun eq => (mem_sdiff.mp (mem_twoTerminals hv)).2 (eq ▸ hy''))
  have hc : connectedOn (core R.graph J) (A.erase U) := by
    refine suppress le_rfl (component_connected ha) ha' ?_
    intro Y hy hey
    rw [only_s _ (mem_erase.mp hy).2 hey]
  obtain ⟨W,hw,hw'⟩ := g.hits ha hz
  have hwne : W ≠ U := by
    rintro rfl
    have hm : Z ∈ usable R.graph J W := mem_usable.mpr ⟨(mem_sdiff.mp (mem_twoTerminals hz)).1,hw'⟩
    rw [a.full,mem_insert,mem_singleton] at hm
    exact (mem_sdiff.mp (mem_twoTerminals hz)).2 ((hm.resolve_right hne).symm ▸ (mem_inter.mp hs₀).2)
  have sub : A.erase U ⊆ J.erase U := erase_subset_erase _ ((component_sub ha).trans inter_subset_left)
  have hr := hc S ha' _ (mem_erase.mpr ⟨hwne,hw⟩)
  have hz' : Z ∈ J.erase U := mem_erase.mpr ⟨fun eq => (mem_sdiff.mp (mem_twoTerminals hz)).2
    (eq.symm ▸ ho),(mem_sdiff.mp (mem_twoTerminals hz)).1⟩
  have hadj : (remaining (q.indexed H) (J.erase U)).Adj W Z :=
    ⟨q.pole_intact_adj hj ha hi hw (mem_sdiff.mp (mem_twoTerminals hz)).1 hw',sub (mem_erase.mpr ⟨hwne,hw⟩),hz'⟩
  refine Reachable.trans (hr.mono ?_) hadj.reachable
  intro X Y he
  exact ⟨q.pole_intact_adj hj ha hi (mem_erase.mp he.2.1).2 (mem_erase.mp (sub he.2.2)).2 he.1,
    sub he.2.1,sub he.2.2⟩

theorem intact_chordless (g : q.TwoPoles J)
    (hm : 2 ≤ (q.strings J).card) (ha : A ∈ q.strings J) (hi : q.StringIntact H J A)
    (h : H ⊆ q.blockEdges J) (hu : U ∈ A) (hv : V ∈ q.terminals J)
    (a : Interior R.graph (q.indexed H) J U S V) (ta : Testable R.graph (q.indexed H) J U S V) :
    q.neighbors U = usable R.graph J U := by
  have hj := g.rel.1
  have hb := (mem_filter.mp hj).1
  obtain ⟨hu',ho⟩ := mem_inter.mp (component_sub ha hu)
  have hv : V ∈ q.twoTerminals J := twoTerminals_of_link hv (component_sub ha hu)
    (mem_usable.mp (show V ∈ usable R.graph J U by rw [a.full];simp)).2
  have hz : ∃ Z ∈ q.twoTerminals J, Z ≠ V := by
    obtain ⟨Z,hz⟩ := card_pos.mp (show 0 < ((q.twoTerminals J).erase V).card by rw [card_erase_of_mem hv,g.two]; decide)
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
    ⟨fun eq => (mem_sdiff.mp (mem_twoTerminals hz)).2 (eq.symm ▸ ho),(mem_sdiff.mp (mem_twoTerminals hz)).1⟩,hf⟩
  have hv' : V ∈ (J.erase U).erase X :=
    mem_erase.mpr ⟨fun eq => hn (by rw [a.full,← eq];simp),a.right.1⟩
  apply chord_separates (mem_filter.mp hj).2 hu' a.full hx' adj hn
  refine Reachable.trans ?_ (g.reach hm ho hz hv (hc hz') hv')
  exact (cluster_connected (q.indexed H) a.flip.right.1 _ (cluster_self _ a.flip.right.1)
    _ hz').mono ((remaining_le (q.indexed_le (h.trans (q.block_sub J))) C).trans
      (remaining_mono _ hc))

variable (g : q.TwoPoles J)
include g

theorem sole (hm : 2 ≤ (q.strings J).card) (hu : U ∈ J ∩ q.ordinary)
    (hv : V ∈ q.terminals J) (hz : Z ∈ q.terminals J)
    (he : usable R.graph J U = {V,Z}) :
    q.neighbors U = usable R.graph J U := by
  have hj := g.rel.1
  have hb := (mem_filter.mp hj).1
  refine Subset.antisymm ?_ (q.usable_neighbors (q.blocks.sub _ hb) _)
  intro X hx
  have hx' := q.witness_neighbors hb (mem_inter.mp hu).1 (mem_inter.mp hu).2 hx
  by_contra hn
  have hsub (Y) (hy : Y ∈ usable R.graph J U) : Y ∈ (J.erase U).erase X := by
    obtain ⟨h₁,h₂,_⟩ := mem_usable.mp hy
    exact mem_erase.mpr ⟨fun eq => hn (eq ▸ hy),mem_erase.mpr ⟨h₂.ne.symm,h₁⟩⟩
  have hv' : V ∈ usable R.graph J U := by rw [he];simp
  have hz' : Z ∈ usable R.graph J U := by rw [he];simp
  apply chord_separates (mem_filter.mp hj).2 (mem_inter.mp hu).1 he hx'
    (q.neighbors_mem hx).2 hn
  exact g.reach hm (mem_inter.mp hu).2 (twoTerminals_of_link hv hu (mem_usable.mp hv').2)
    (twoTerminals_of_link hz hu (mem_usable.mp hz').2) (hsub V hv') (hsub Z hz')

theorem within (h : Forest H (q.heavyPool J)) (ha : A ∈ q.strings J) (hu : U ∈ A)
    (hv : V ∈ A) : (remaining (q.indexed H) J).Reachable U V := by
  refine propagate_reachable (component_connected ha _ hu _ hv)
    (fun V => (remaining (q.indexed H) J).Reachable U V) (.refl _) ?_
  intro X Y hr he
  obtain ⟨hx,ho⟩ := mem_inter.mp (component_sub ha he.2.1)
  exact hr.trans (q.basis_join h g.rel.1 hx ho
    (mem_usable.mpr ⟨(mem_inter.mp (component_sub ha he.2.2)).1,he.1⟩))

theorem reachable (hm : 2 ≤ (q.strings J).card) (h : Forest H (q.heavyPool J))
    (hu : U ∈ J ∩ q.ordinary) (hv : V ∈ q.neighbors U) :
    (remaining (q.indexed H) J).Reachable U V := by
  let A := cluster (core R.graph J) (J ∩ q.ordinary) U
  have ha : A ∈ q.strings J := mem_image_of_mem _ hu
  have hU : U ∈ A := cluster_self _ hu
  rcases mem_union.mp (g.confined hm ha hU hv) with hV|hV
  · exact g.within h ha hU hV
  obtain ⟨X,hx,he⟩ := g.hits ha hV
  obtain ⟨hx',ho⟩ := mem_inter.mp (component_sub ha hx)
  exact (g.within h ha hU hx).trans (q.basis_join h g.rel.1 hx' ho
    (mem_usable.mpr ⟨(mem_sdiff.mp (mem_twoTerminals hV)).1,he⟩))

theorem equal_contact (hm : 2 ≤ (q.strings J).card) (hh : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) (hu : U ∈ J ∩ q.ordinary) :
    q.valence T U ≤ q.valence H U := by
  rw [q.neighbor_valence t.sub,q.neighbor_valence (hh.sub.trans inter_subset_right)]
  refine card_le_card fun V hv => ?_
  obtain ⟨hV,ha⟩ := mem_filter.mp hv
  have hg := q.indexed_le (t.sub.trans (q.block_sub _)) ha
  have hJ := q.blocks.sub J (mem_filter.mp g.rel.1).1
  have hr := g.reachable hm hh hu (mem_filter.mpr ⟨hJ hV,hg⟩)
  obtain ⟨i,j,rfl,rfl,ha⟩ := ha
  have h₁ : (edgeGraph H).Reachable i j :=
    q.indexed_reach.mpr (hr.mono (remaining_mono _ hJ))
  have he : s(i,j) ∈ H := by
    by_contra hn
    apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp t.acyclic ha)
    refine h₁.mono ?_
    intro a b h
    refine deleteEdges_adj.mpr ⟨edgeGraph_mono hk h,?_⟩
    intro ht'
    exact hn ((Set.mem_singleton_iff.mp ht') ▸ (edgeGraph_adj.mp h).1)
  exact mem_filter.mpr ⟨hV,q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨he,ha.ne⟩)⟩

end TwoPoles
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TwoPoles.equal_contact
#print axioms Reservations.Bands.Region.Schedule.TwoPoles.intact_chordless
