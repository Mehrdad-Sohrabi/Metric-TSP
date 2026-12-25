import Reservations.PathTodayBoundary

/-!
# §6.7. Two nonisolated terminals and several isolates

Removing either pole leaves every isolate connected to the other
using terminals alone. For at least two strings this gives the
second bypass for every string, even with many isolated terminals.
The following arguments extend the three-terminal lemmas.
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


def twoTerminals (q : Schedule R R.children) (J) := q.terminals J \ q.isolates J

theorem mem_twoTerminals (hv : V ∈ q.twoTerminals J) : V ∈ q.terminals J := (mem_sdiff.mp hv).1

theorem twoTerminals_of_link (hv : V ∈ q.terminals J) (hu : U ∈ J ∩ q.ordinary)
    (he : (core R.graph J).Adj U V) : V ∈ q.twoTerminals J := by
  refine mem_sdiff.mpr ⟨hv,fun hi => ?_⟩
  exact disjoint_left.mp (mem_filter.mp hi).2 (mem_usable.mpr ⟨(mem_inter.mp hu).1,he.symm⟩)
    (mem_inter.mp hu).2

structure TwoPoles (q : Schedule R R.children) (J : Finset (Piece n)) : Prop where
  rel : q.relevant J
  size : (q.terminals J).card = (q.isolates J).card + 2
  many : 2 ≤ (q.isolates J).card

namespace TwoPoles
variable (h : q.TwoPoles J)
include h

theorem two : (q.twoTerminals J).card = 2 := by
  rw [twoTerminals,card_sdiff_of_subset (show q.isolates J ⊆ q.terminals J from filter_subset _ _),
    h.size]
  omega

theorem distinct (hu : U ∈ q.twoTerminals J) (hv : V ∈ q.twoTerminals J) (hz : Z ∈ q.twoTerminals J)
    (hv' : V ≠ U) (hz' : Z ≠ U) : V = Z := by
  have hh : ((q.twoTerminals J).erase U).card ≤ 1 := by rw [card_erase_of_mem hu,h.two]
  exact card_le_one.mp hh _ (mem_erase.mpr ⟨hv',hv⟩) _ (mem_erase.mpr ⟨hz',hz⟩)

theorem hits (ha : A ∈ q.strings J) (hv : V ∈ q.twoTerminals J) :
    ∃ U ∈ A, (core R.graph J).Adj U V := by
  obtain ⟨p,r,hne,he⟩ := q.string_ends h.rel.1 (q.rim_two h.rel) ha
  have hp : p ∈ q.ends J A := he.symm ▸ mem_insert_self _ _
  have hr : r ∈ q.ends J A := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨hp₁,hp₂,hp₃⟩ := directed_mem.mp hp
  obtain ⟨hr₁,hr₂,hr₃⟩ := directed_mem.mp hr
  have ep := twoTerminals_of_link hp₂ (component_sub ha hp₁) hp₃
  have er := twoTerminals_of_link hr₂ (component_sub ha hr₁) hr₃
  by_cases he : V = p.2
  · subst V
    exact ⟨p.1,hp₁,hp₃⟩
  rw [h.distinct ep hv er he hne.symm]
  exact ⟨r.1,hr₁,hr₃⟩

theorem components (hh : Forest H (q.heavyPool J)) :
    (q.heavyClasses H J).card = 1 := by
  have h₀ := q.classes_positive h.rel.2.1 H
  have h₁ := q.classes_bound h.rel.1 hh (q.rim_two h.rel)
  rw [h.size] at h₁
  omega


theorem rank : (q.strings J).card = q.cycles J + 1 := by
  obtain ⟨H,hh⟩ := q.basis J
  have hf := (q.block_sub J).trans q.F_sub
  obtain ⟨T,ht,hk⟩ := Paths.Graphic.extend hf (hh.sub.trans inter_subset_right) hh.acyclic
  have he := q.rank_excess h.rel hh ht hk
  have hc := q.completion_count h.rel.1 hh ht hk
  rw [h.size] at he
  rw [h.components hh] at hc
  omega

theorem via_terminals (hw : W ∈ q.isolates J) (hv : V ∈ q.twoTerminals J)
    (hz : Z ∈ q.twoTerminals J) (ne : Z ≠ V) :
    (remaining R.graph (q.terminals J)).Reachable W V := by
  have hw' := (mem_filter.mp hw).1
  have hz' := (mem_sdiff.mp (mem_twoTerminals hz)).1
  have hv' := (mem_sdiff.mp (mem_twoTerminals hv)).1
  have he := (mem_filter.mp h.rel.1).2.core_biconnected.erase Z hz' W
    (mem_erase.mpr ⟨fun he => (mem_sdiff.mp hz).2 (he ▸ hw),(mem_sdiff.mp hw').1⟩)
    V (mem_erase.mpr ⟨ne.symm,hv'⟩)
  let M := remaining R.graph (q.terminals J)
  have path := propagate_reachable he (fun Y => M.Reachable W V ∨
    Y ∈ q.isolates J ∧ M.Reachable W Y) (.inr ⟨hw,.refl _⟩)
  have goal : M.Reachable W V ∨ V ∈ q.isolates J ∧ M.Reachable W V := by
    refine path ?_
    intro A B ha hB
    rcases ha with done|⟨ha,hwa⟩
    · exact .inl done
    have hb : B ∈ q.terminals J := mem_sdiff.mpr ⟨(mem_erase.mp hB.2.2).2,
      disjoint_left.mp (mem_filter.mp ha).2 (mem_usable.mpr ⟨(mem_erase.mp hB.2.2).2,hB.1⟩)⟩
    have hwb := hwa.trans (Adj.reachable (show M.Adj A B from
      ⟨hB.1.1,(mem_filter.mp ha).1,hb⟩))
    by_cases hi : B ∈ q.isolates J
    · exact .inr ⟨hi,hwb⟩
    exact .inl ((h.distinct hz (mem_sdiff.mpr ⟨hb,hi⟩) hv (mem_erase.mp hB.2.2).1
      ne.symm) ▸ hwb)
  exact goal.elim id And.right

theorem reach (hm : 2 ≤ (q.strings J).card) (ho : U ∈ q.ordinary)
    (hv : V ∈ q.twoTerminals J) (hz : Z ∈ q.twoTerminals J)
    (hv' : V ∈ (J.erase U).erase X) (hz' : Z ∈ (J.erase U).erase X) :
    (remaining R.graph ((J.erase U).erase X)).Reachable V Z := by
  let M := remaining R.graph ((J.erase U).erase X)
  by_cases hX : X ∈ q.ordinary
  · by_cases eq : V = Z
    · rw [eq]
    obtain ⟨W,hw⟩ := card_pos.mp ((by decide : 0 < 2).trans_le h.many)
    have ht : q.terminals J ⊆ (J.erase U).erase X := fun _ hy =>
      mem_erase.mpr ⟨fun g => (mem_sdiff.mp hy).2 (g.symm ▸ hX),
        mem_erase.mpr ⟨fun g => (mem_sdiff.mp hy).2 (g.symm ▸ ho),(mem_sdiff.mp hy).1⟩⟩
    exact ((h.via_terminals hw hv hz (Ne.symm eq)).symm.trans
      (h.via_terminals hw hz hv eq)).mono (remaining_mono _ ht)
  obtain ⟨A,ha,hu⟩ : ∃ A ∈ q.strings J, U ∉ A := by
    by_contra! hU
    have hs : q.strings J ⊆ {cluster (core R.graph J) (J ∩ q.ordinary) U} :=
      fun _ ha => mem_singleton.mpr (component_eq ha (hU _ ha))
    have hc := card_le_card hs
    rw [card_singleton] at hc
    omega
  obtain ⟨P,hp,h₁⟩ := h.hits ha hv
  obtain ⟨Q,hq,h₂⟩ := h.hits ha hz
  have sub : A ⊆ (J.erase U).erase X := by
    intro Y hy
    obtain ⟨hy',ho'⟩ := mem_inter.mp (component_sub ha hy)
    exact mem_erase.mpr ⟨fun eq => hX (eq ▸ ho'),mem_erase.mpr ⟨fun eq => hu (eq ▸ hy),hy'⟩⟩
  have hp' : M.Adj V P := ⟨h₁.1.symm,hv',sub hp⟩
  have hq' : M.Adj Q Z := ⟨h₂.1,sub hq,hz'⟩
  exact hp'.reachable.trans (((component_connected ha _ hp _ hq).mono
    ((remaining_le core_le A).trans (remaining_mono _ sub))).trans hq'.reachable)

end TwoPoles
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TwoPoles.reach
