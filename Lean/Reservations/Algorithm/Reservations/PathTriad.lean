import Reservations.PathInnerBridges
import Reservations.PathParallelPrice

/-!
# Three terminals with one isolated terminal
The two remaining terminals are the ends of every string. The isolated
terminal supplies a further two-edge path in the core.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3200000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V W X Y Z : Piece n}
  {H T : Labels q.final.card} {S : q.PriceSeed} {B : q.BlockTrees}

def poles (q : Schedule R R.children) (J) := q.terminals J \ q.isolates J

structure Triad (q : Schedule R R.children) (J : Finset (Piece n)) : Prop where
  rel : q.relevant J
  three : (q.terminals J).card = 3
  one : (q.isolates J).card = 1

theorem pole_is_terminal (hv : V ∈ q.poles J) : V ∈ q.terminals J := (mem_sdiff.mp hv).1

theorem pole_of_link (hv : V ∈ q.terminals J) (hu : U ∈ J ∩ q.ordinary)
    (he : (core R.graph J).Adj U V) : V ∈ q.poles J := by
  refine mem_sdiff.mpr ⟨hv,fun hi => ?_⟩
  exact disjoint_left.mp (mem_filter.mp hi).2 (mem_usable.mpr ⟨(mem_inter.mp hu).1,he.symm⟩)
    (mem_inter.mp hu).2

namespace Triad
variable (h : q.Triad J)
include h

theorem two : (q.poles J).card = 2 := by
  rw [poles,card_sdiff_of_subset (show q.isolates J ⊆ q.terminals J from filter_subset _ _),
    h.three,h.one]

theorem distinct (hu : U ∈ q.poles J) (hv : V ∈ q.poles J) (hz : Z ∈ q.poles J)
    (hv' : V ≠ U) (hz' : Z ≠ U) : V = Z := by
  have hh : ((q.poles J).erase U).card ≤ 1 := by rw [card_erase_of_mem hu,h.two]
  exact card_le_one.mp hh _ (mem_erase.mpr ⟨hv',hv⟩) _ (mem_erase.mpr ⟨hz',hz⟩)

theorem degree (hw : W ∈ q.isolates J) : usable R.graph J W = q.poles J := by
  have hw' := (mem_sdiff.mp (mem_filter.mp hw).1).1
  refine eq_of_subset_of_card_le ?_ (h.two.le.trans ((mem_filter.mp h.rel.1).2.two hw'))
  intro V hv
  have hn := disjoint_left.mp (mem_filter.mp hw).2 hv
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_usable.mp hv).1,hn⟩,fun hV => ?_⟩
  exact (mem_usable.mp hv).2.1.ne (card_le_one.mp h.one.le _ hw _ hV)

theorem marked_sub : q.marked J ⊆ q.poles J := by
  intro V hv
  refine mem_sdiff.mpr ⟨q.mark_terminal_base J hv,fun hi => ?_⟩
  have he := (mem_filter.mp hv).2.2.2.1
  rw [h.degree hi,h.two] at he
  contradiction

theorem hits (ha : A ∈ q.strings J) (hv : V ∈ q.poles J) :
    ∃ U ∈ A, (core R.graph J).Adj U V := by
  obtain ⟨p,r,hne,he⟩ := q.string_ends h.rel.1 (q.relevant_two h.rel) ha
  have hp : p ∈ q.ends J A := he.symm ▸ mem_insert_self _ _
  have hr : r ∈ q.ends J A := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨hp₁,hp₂,hp₃⟩ := directed_mem.mp hp
  obtain ⟨hr₁,hr₂,hr₃⟩ := directed_mem.mp hr
  have ep := pole_of_link hp₂ (component_sub ha hp₁) hp₃
  have er := pole_of_link hr₂ (component_sub ha hr₁) hr₃
  by_cases he : V = p.2
  · subst V
    exact ⟨p.1,hp₁,hp₃⟩
  rw [h.distinct ep hv er he hne.symm]
  exact ⟨r.1,hr₁,hr₃⟩

theorem components (hh : Forest H (q.heavyPool J)) :
    (q.heavyClasses H J).card = 1 := by
  have h₀ := q.classes_positive h.rel.2.1 H
  have h₁ := q.classes_bound h.rel.1 hh (q.relevant_two h.rel)
  rw [h.three,h.one] at h₁
  omega

theorem extensions (hh : Forest H (q.heavyPool J)) (ht : Forest T (q.blockEdges J))
    (hk : H ⊆ T) : (T \ H).card = 1 := by
  have he := q.completion_count h.rel.1 hh ht hk
  rw [h.components hh,h.one] at he
  omega

theorem rank : (q.strings J).card = q.cycles J + 1 := by
  obtain ⟨H,hh⟩ := q.basis J
  have hf := (q.block_sub J).trans q.F_sub
  obtain ⟨T,ht,hk⟩ := Paths.Graphic.extend hf (hh.sub.trans inter_subset_right) hh.acyclic
  have he := q.rank_excess h.rel hh ht hk
  rw [h.three,h.extensions hh ht hk] at he
  omega

theorem reach (hm : 2 ≤ (q.strings J).card) (ho : U ∈ q.ordinary)
    (hv : V ∈ q.poles J) (hz : Z ∈ q.poles J)
    (hv' : V ∈ (J.erase U).erase X) (hz' : Z ∈ (J.erase U).erase X) :
    (remaining R.graph ((J.erase U).erase X)).Reachable V Z := by
  let M := remaining R.graph ((J.erase U).erase X)
  obtain ⟨W,hw⟩ := card_pos.mp (show 0 < (q.isolates J).card by rw [h.one];decide)
  have hw' := mem_sdiff.mp (mem_filter.mp hw).1
  by_cases hn : W ≠ X
  · have hwJ := mem_erase.mpr ⟨hn,mem_erase.mpr ⟨fun h => hw'.2 (h.symm ▸ ho),hw'.1⟩⟩
    have h₁ : M.Adj W V := ⟨(mem_usable.mp ((h.degree hw).symm ▸ hv)).2.1,hwJ,hv'⟩
    have h₂ : M.Adj W Z := ⟨(mem_usable.mp ((h.degree hw).symm ▸ hz)).2.1,hwJ,hz'⟩
    exact h₁.symm.reachable.trans h₂.reachable
  have hx : X = W := (not_ne_iff.mp hn).symm
  subst X
  obtain ⟨A,ha,hu⟩ : ∃ A ∈ q.strings J, U ∉ A := by
    by_contra! hU
    have hs : q.strings J ⊆ {cluster (core R.graph J) (J ∩ q.ordinary) U} :=
      fun _ ha => mem_singleton.mpr (component_eq ha (hU _ ha))
    have hc := card_le_card hs
    rw [card_singleton] at hc
    omega
  obtain ⟨P,hp,h₁⟩ := h.hits ha hv
  obtain ⟨Q,hq,h₂⟩ := h.hits ha hz
  have sub : A ⊆ (J.erase U).erase W := by
    intro Y hy
    obtain ⟨hy',ho'⟩ := mem_inter.mp (component_sub ha hy)
    exact mem_erase.mpr ⟨fun eq => hw'.2 (eq ▸ ho'),mem_erase.mpr ⟨fun eq => hu (eq ▸ hy),hy'⟩⟩
  have hp' : M.Adj V P := ⟨h₁.1.symm,hv',sub hp⟩
  have hq' : M.Adj Q Z := ⟨h₂.1,sub hq,hz'⟩
  exact hp'.reachable.trans (((component_connected ha _ hp _ hq).mono
    ((remaining_le core_le A).trans (remaining_mono _ sub))).trans hq'.reachable)

end Triad
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Triad.reach
