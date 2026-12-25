import Reservations.PathParallelCuts
import Reservations.PathMarkComponents
/-!
# Two terminals joined by exactly two nonempty strings (§6)
A usable edge between the terminals would keep them mutually reachable
while removing any interior vertex and a cross-string neighbour.
Consequently there could be no cross-string edge, contradicting
usability of the terminal edge itself.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J A : Finset (Piece n)}
  {U V W X Z : Piece n}

theorem pair_confined (hj : q.relevant J) 
    (direct : ∀ u ∈ q.terminals J, ∀ v ∈ q.terminals J, u ≠ v → R.graph.Adj u v) (ha : A ∈ q.strings J) (hu : U ∈ A)
    (hx : X ∈ q.neighbors U) : X ∈ A ∪ q.terminals J := by
  have hb := (mem_filter.mp hj.1).1
  have hc := (mem_filter.mp hj.1).2
  obtain ⟨hu',ho⟩ := mem_inter.mp (component_sub ha hu)
  have hx' := q.witness_neighbors hb hu' ho hx
  by_contra hn
  have hw (Y) (hy : Y ∈ usable R.graph J U) : Y ∈ A ∪ q.terminals J := by
    obtain ⟨hy,hadj⟩ := mem_usable.mp hy
    by_cases hy' : Y ∈ q.ordinary
    · exact mem_union_left _ (component_adj ha hu (mem_inter.mpr ⟨hy,hy'⟩) hadj)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hy,hy'⟩)
  obtain ⟨V,hv⟩ := q.terminal_present hj
  have avoid (Y) (hy : Y ∈ A ∪ q.terminals J) (h : Y ∈ J.erase U) :
      Y ∈ (J.erase U).erase X := mem_erase.mpr ⟨fun eq => hn (eq ▸ hy),h⟩
  have terminal (Y) (hy : Y ∈ q.terminals J) : Y ∈ (J.erase U).erase X :=
    avoid Y (mem_union_right _ hy) (mem_erase.mpr
      ⟨fun eq => (mem_sdiff.mp hy).2 (eq.symm ▸ ho),(mem_sdiff.mp hy).1⟩)
  let M := remaining R.graph ((J.erase U).erase X)
  have conn (Y) (hy : Y ∈ usable R.graph J U) : M.Reachable V Y := by
    have hy' := mem_usable.mp hy
    have hr := hc.core_biconnected.erase U hu' V (mem_erase.mp (terminal _ hv)).2
      Y (mem_erase.mpr ⟨hy'.2.1.ne.symm,hy'.1⟩)
    refine propagate_reachable hr (fun Z => Z ∈ A ∪ q.terminals J → M.Reachable V Z)
      (fun _ => .refl _) ?_ (hw _ hy)
    intro P Q ih he hQ
    rcases mem_union.mp hQ with hqa|hqt
    · have hP : P ∈ A ∪ q.terminals J := by
        have hp := (mem_erase.mp he.2.1).2
        by_cases hop : P ∈ q.ordinary
        · exact mem_union_left _ (component_adj ha hqa (mem_inter.mpr ⟨hp,hop⟩) he.1.symm)
        exact mem_union_right _ (mem_sdiff.mpr ⟨hp,hop⟩)
      exact (ih hP).trans (Adj.reachable (show M.Adj P Q from
        ⟨he.1.1,avoid _ hP he.2.1,avoid _ hQ he.2.2⟩))
    by_cases he : V = Q
    · rw [he]
    exact Adj.reachable (show M.Adj V Q from ⟨direct V hv Q hqt he, terminal _ hv, terminal _ hqt⟩)
  obtain ⟨Y,Z,_,he⟩ := card_eq_two.mp (q.ordinary_degree hb hu' ho)
  apply chord_separates hc hu' he hx' (q.neighbors_mem hx).2 (fun h => hn (hw X h))
  exact (conn Y (by rw [he];simp)).symm.trans (conn Z (by rw [he];simp))

theorem no_terminal_link (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (hs : (q.strings J).card = 2) (hu : U ∈ q.terminals J)
    (hv : V ∈ q.terminals J) (link : V ∈ usable R.graph J U) : False := by
  obtain ⟨_,uv,conn⟩ := mem_usable.mp link
  have ends (W) (hw : W ∈ q.terminals J) : W = U ∨ W = V :=
    or_iff_not_imp_left.mpr (fun h => q.two_other ht hu hw hv h uv.ne.symm)
  have direct : ∀ u ∈ q.terminals J, ∀ v ∈ q.terminals J, u ≠ v → R.graph.Adj u v := by
    intro u h₁ v h₂ ne
    rcases ends _ h₁ with rfl|rfl <;> rcases ends _ h₂ with rfl|rfl <;>
      first | exact uv | exact uv.symm | contradiction
  obtain ⟨A,B,ne,he⟩ := card_eq_two.mp hs
  have ha : A ∈ q.strings J := he.symm ▸ mem_insert_self _ _
  have hb : B ∈ q.strings J := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨a,ea⟩ := component_nonempty ha
  obtain ⟨b,eb⟩ := component_nonempty hb
  have remain {Y} (hY : Y ∈ J ∩ q.ordinary) : Y ∈ (J.erase U).erase V :=
    mem_erase.mpr ⟨fun e => (mem_sdiff.mp hv).2 (e ▸ (mem_inter.mp hY).2),
      mem_erase.mpr ⟨fun e => (mem_sdiff.mp hu).2 (e ▸ (mem_inter.mp hY).2),(mem_inter.mp hY).1⟩⟩
  have hr := conn a (remain (component_sub ha ea)) b (remain (component_sub hb eb))
  have sub := q.blocks.sub _ (mem_filter.mp hj.1).1
  have eq : b ∈ A := by
    refine propagate_reachable hr (· ∈ A) ea ?_
    intro Y Z hy edge
    obtain ⟨nz,hz⟩ := mem_erase.mp edge.2.2
    obtain ⟨nu,zj⟩ := mem_erase.mp hz
    have adj : Z ∈ q.neighbors Y := mem_filter.mpr ⟨sub zj,edge.1⟩
    exact (mem_union.mp (q.pair_confined hj direct ha hy adj)).resolve_right
      (fun h => (ends Z h).elim nu nz)
  exact ne ((component_eq ha eq).trans (component_eq hb eb).symm)

theorem unique_end (hj : J ∈ q.cyclic) (ht : (q.terminals J).card = 2)
    (ha : A ∈ q.strings J) {Y Z : Piece n} (hy : (Y,U) ∈ q.ends J A)
    (hz : (Z,U) ∈ q.ends J A) : Y = Z := by
  obtain ⟨p,r,ne,he⟩ := q.string_ends hj ht.ge ha
  rw [he,mem_insert,mem_singleton] at hy hz
  rcases hy with hy|hy <;> rcases hz with hz|hz
  · exact congrArg Prod.fst (hy.trans hz.symm)
  · exact (ne ((show U = p.2 from congrArg Prod.snd hy).symm.trans (show U = r.2 from congrArg Prod.snd hz))).elim
  · exact (ne ((show U = p.2 from congrArg Prod.snd hz).symm.trans (show U = r.2 from congrArg Prod.snd hy))).elim
  exact congrArg Prod.fst (hy.trans hz.symm)

theorem parallel_pair_unmarked (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (hs : (q.strings J).card = 2) : q.marked J = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro U hu
  have ut := q.mark_terminal_base J hu
  let C := cluster (core R.graph J) (J ∩ q.ordinary)
  have atEnd {Y} (hy : Y ∈ usable R.graph J U) :
      C Y ∈ q.strings J ∧ (Y,U) ∈ q.ends J (C Y) := by
    have h := mem_usable.mp hy
    have hv : Y ∈ J ∩ q.ordinary := mem_inter.mpr ⟨h.1,by
      by_contra hn
      exact q.no_terminal_link hj ht hs ut (mem_sdiff.mpr ⟨h.1,hn⟩) hy⟩
    have e : (core R.graph J).Adj U Y := h.2
    exact ⟨mem_image_of_mem _ hv,directed_mem.mpr ⟨cluster_self _ hv,ut,e.symm⟩⟩
  have inj : Set.InjOn C (usable R.graph J U) := by
    intro Y hy Z hz eq
    have zz := (atEnd hz).2
    rw [← show C Y = C Z from eq] at zz
    exact q.unique_end hj.1 ht (atEnd hy).1 (atEnd hy).2 zz
  have sub : (usable R.graph J U).image C ⊆ q.strings J := by
    intro A ha
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp ha
    exact (atEnd hy).1
  have bound := card_le_card sub
  rw [card_image_of_injOn inj,(mem_filter.mp hu).2.2.2.1,hs] at bound
  omega

#print axioms parallel_pair_unmarked
end Reservations.Bands.Region.Schedule
