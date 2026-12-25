import Reservations.PathTodayClassCount
import Reservations.PathTodayCycleCut

/-!
# §6.7. Local bypasses for a heavy component with two terminals

The block can contain other nontrivial heavy components as well as
isolates. From any terminal outside the chosen component, connectivity
after deleting the opposite pole supplies a path up to the first
entrance in the component. This gives a bypass outside it. A surviving
string gives a second bypass, inside the component.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 3700000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A K : Finset (Piece n)}
  {U V W X Y Z : Piece n} {H : Labels q.final.card}

structure LocalPair (q : Schedule R R.children) (H : Labels q.final.card)
    (J K : Finset (Piece n)) : Prop where
  rel : q.relevant J
  base : Forest H (q.heavyPool J)
  pair : K ∈ q.pairClasses H J
  many : 3 ≤ (q.terminals J).card

namespace LocalPair
variable (g : q.LocalPair H J K)
include g

theorem class_mem : K ∈ q.heavyClasses H J := (mem_filter.mp g.pair).1

theorem comp : K ∈ clusters (q.indexed H) J := (mem_selected.mp g.class_mem).1

theorem two : (K ∩ q.terminals J).card = 2 := (mem_filter.mp g.pair).2

theorem adj_in (hu : U ∈ K) (hv : V ∈ J) (ho : U ∈ q.ordinary ∨ V ∈ q.ordinary)
    (he : (core R.graph J).Adj U V) : V ∈ K := by
  have hu' := component_sub g.comp hu
  rw [component_eq g.comp hu]
  refine mem_cluster.mpr ⟨hv,?_⟩
  rcases ho with h|h
  · exact q.basis_join g.base g.rel.1 hu' h (mem_usable.mpr ⟨hv,he⟩)
  exact (q.basis_join g.base g.rel.1 hv h (mem_usable.mpr ⟨hu',he.symm⟩)).symm

theorem distinct (hu : U ∈ K ∩ q.terminals J) (hv : V ∈ K ∩ q.terminals J)
    (hz : Z ∈ K ∩ q.terminals J) (hv' : V ≠ U) (hz' : Z ≠ U) : V = Z := by
  have hh : ((K ∩ q.terminals J).erase U).card ≤ 1 := by rw [card_erase_of_mem hu,g.two]
  exact card_le_one.mp hh _ (mem_erase.mpr ⟨hv',hv⟩) _ (mem_erase.mpr ⟨hz',hz⟩)

theorem hits (ha : A ∈ q.strings J) (hs : A ⊆ K) (hv : V ∈ K ∩ q.terminals J) :
    ∃ U ∈ A, (core R.graph J).Adj U V := by
  obtain ⟨p,r,hne,he⟩ := q.string_ends g.rel.1 (q.rim_two g.rel) ha
  have hp : p ∈ q.ends J A := he.symm ▸ mem_insert_self _ _
  have hr : r ∈ q.ends J A := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hin {Y Z} (hy : (Y,Z) ∈ q.ends J A) : Z ∈ K ∩ q.terminals J := by
    obtain ⟨hY,hZ,he⟩ := directed_mem.mp hy
    exact mem_inter.mpr ⟨g.adj_in (hs hY) (mem_sdiff.mp hZ).1
      (.inl (mem_inter.mp (component_sub ha hY)).2) he,hZ⟩
  have ep := hin hp
  have er := hin hr
  by_cases h : V = p.2
  · subst V
    exact ⟨p.1,(directed_mem.mp hp).1,(directed_mem.mp hp).2.2⟩
  rw [g.distinct ep hv er h hne.symm]
  exact ⟨r.1,(directed_mem.mp hr).1,(directed_mem.mp hr).2.2⟩

theorem outside_path (hw : W ∈ J \ K) (hv : V ∈ K ∩ q.terminals J)
    (hz : Z ∈ K ∩ q.terminals J) (ne : Z ≠ V) :
    (remaining R.graph (insert V (J \ K))).Reachable W V := by
  have hz' := component_sub g.comp (mem_inter.mp hz).1
  have hv' := component_sub g.comp (mem_inter.mp hv).1
  have he := (mem_filter.mp g.rel.1).2.core_biconnected.erase Z hz' W
    (mem_erase.mpr ⟨fun h => (mem_sdiff.mp hw).2 (h.symm ▸ (mem_inter.mp hz).1),
      (mem_sdiff.mp hw).1⟩) V (mem_erase.mpr ⟨ne.symm,hv'⟩)
  let M := remaining R.graph (insert V (J \ K))
  let P := fun Y => M.Reachable W V ∨ Y ∈ J \ K ∧ M.Reachable W Y
  have hc : P V := by
    refine propagate_reachable he P (.inr ⟨hw,.refl _⟩) ?_
    intro A B ha hB
    rcases ha with hh|⟨ha,hr⟩
    · exact .inl hh
    have hb := mem_erase.mp hB.2.2
    have step (h : B ∈ insert V (J \ K)) : M.Reachable W B :=
      hr.trans (Adj.reachable (show M.Adj A B from
        ⟨hB.1.1,mem_insert_of_mem ha,h⟩))
    by_cases h : B ∈ K
    · have ht : B ∈ q.terminals J := mem_sdiff.mpr ⟨hb.2,fun ho =>
        (mem_sdiff.mp ha).2 (g.adj_in h (mem_sdiff.mp ha).1 (.inl ho) hB.1.symm)⟩
      have eq := g.distinct hz (mem_inter.mpr ⟨h,ht⟩) hv hb.1 ne.symm
      subst B
      exact .inl (step (mem_insert_self _ _))
    have ho := mem_sdiff.mpr ⟨hb.2,h⟩
    exact .inr ⟨ho,step (mem_insert_of_mem ho)⟩
  exact hc.elim id And.right

theorem outer_bypass (hu : U ∈ K) (hx : X ∈ K)
    (hv : V ∈ K ∩ q.terminals J) (hz : Z ∈ K ∩ q.terminals J)
    (hv' : V ∈ (J.erase U).erase X) (hz' : Z ∈ (J.erase U).erase X) :
    (remaining R.graph ((J.erase U).erase X)).Reachable V Z := by
  by_cases eq : V = Z
  · rw [eq]
  obtain ⟨W,hw⟩ : (q.terminals J \ K).Nonempty := by
    have h₀ := card_sdiff_add_card_inter (q.terminals J) K
    rw [inter_comm,g.two] at h₀
    have := g.many
    exact card_pos.mp (by omega)
  have hW : W ∈ J \ K := sdiff_subset_sdiff (q.terminal_sub J) Subset.rfl hw
  have hs : J \ K ⊆ (J.erase U).erase X := fun _ h =>
    mem_erase.mpr ⟨fun he => (mem_sdiff.mp h).2 (he.symm ▸ hx),
      mem_erase.mpr ⟨fun he => (mem_sdiff.mp h).2 (he.symm ▸ hu),(mem_sdiff.mp h).1⟩⟩
  exact ((g.outside_path hW hv hz (Ne.symm eq)).symm.mono
    (remaining_mono _ (insert_subset hv' hs))).trans
    ((g.outside_path hW hz hv eq).mono (remaining_mono _ (insert_subset hz' hs)))

end LocalPair
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.LocalPair.outer_bypass
