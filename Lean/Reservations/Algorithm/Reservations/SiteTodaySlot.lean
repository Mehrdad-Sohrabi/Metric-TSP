import Reservations.SiteTodayStatic
import Reservations.SiteClasses
/-!
# Ordinary attachments in the quotient (§11)

The chosen class may contain several of the original components.
Only original live children are allowed as endpoints. Consequently
either orientation of an attachment in the quotient preserves every
earlier parity decision. This also covers the original singleton
component, with no changed labels.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 1800000
set_option maxRecDepth 8100
variable {n m : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i l : Fin L.m}

structure Slot (L : d.Schedules hx) (i : Fin L.m) where
  U : Piece n
  V : Piece n
  C : Piece n
  ends : L.Ends i U V
  localClass : C ⊆ L.rest i
  mate : Label n
  link : Label n
  swap : Label n
  pair : mate ∈ betweenEdges U V
  second : link ∈ betweenEdges V C
  repair : swap ∈ betweenEdges U C
  cheapMate : c mate < L.topPrice i
  cheapLink : c link < L.topPrice i

theorem before_site (h : i < l) : L.DecidedBefore l i := by
  rcases L.rank h with lt|⟨eq,_⟩
  · exact .inl lt
  by_cases a : L.site i = L.site l
  · exact .inr (.inr ⟨a.symm,L.order h a⟩)
  exact .inr (.inl ⟨eq,Ne.symm a⟩)

theorem end_rest {U : Piece n} (hu : U ∈ (L.step i).ends) : Disjoint U (L.rest i) := by
  refine disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨V,hV,hv'⟩ := mem_biUnion.mp hw
  exact disjoint_left.mp ((L.site i).children_disjoint (L.removal_parent i hu)
    ((L.avail i).sub ((L.step i).rest_sub hV))
    (fun e => disjoint_left.mp (L.step i).disjoint_ends (e ▸ hu) hV)) hv hv'

namespace Slot
variable (D : Slot L i)

theorem sep : Disjoint D.U D.V := by
  have h : Disjoint (L.U i) (L.V i) := Bands.Region.Step.disjoint_uv (L.avail i)
  rcases D.ends with e|e
  · rw [e.1,e.2];exact h
  rw [e.1,e.2];exact h.symm

theorem left : Disjoint D.U D.C := (end_rest D.ends.mem.1).mono_right D.localClass
theorem right : Disjoint D.V D.C := (end_rest D.ends.mem.2).mono_right D.localClass

theorem mate_band : d.band D.mate = d.s (L.site i).level :=
  d.band_eq.mpr ⟨(L.end_cell D.ends.mem.1).1.price D.sep D.pair,D.cheapMate⟩

theorem link_band : d.band D.link = d.s (L.site i).level :=
  d.band_eq.mpr ⟨(L.end_cell D.ends.mem.2).1.price D.right D.second,D.cheapLink⟩

theorem positive_stage {U V : Piece n} {e : Label n} (hu : U ∈ (L.step i).ends)
    (dis : Disjoint U V) (link : e ∈ betweenEdges U V)
    (band : d.band e = d.s (L.site i).level) : 0 < L.stage e := by
  have cross : e ∈ cutEdges U := by
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp link).2
    exact mem_cutEdges_pair.mpr (.inl ⟨ha,disjoint_left.mp dis.symm hb⟩)
  have touch : e ∈ L.touches i := by
    rcases mem_insert.mp hu with rfl|hv
    · exact mem_union_left _ cross
    obtain rfl := mem_singleton.mp hv
    exact mem_union_right _ cross
  exact (Nat.zero_le _).trans_lt (L.stage_hit (i:=i) (mem_filter.mpr ⟨mem_univ _,band,touch⟩))

theorem mate_hit : 0 < L.stage D.mate :=
  positive_stage D.ends.mem.1 D.sep D.pair D.mate_band

theorem link_hit : 0 < L.stage D.link :=
  positive_stage D.ends.mem.2 D.right D.second D.link_band

theorem safe (h : i < l) {X : Piece n} (H : X ∈ (L.step l).ends) :
    D.mate ∉ cutEdges X ∧ D.link ∉ cutEdges X ∧ D.swap ∉ cutEdges X := by
  have U := L.ends_live D.ends.mem.1
  have V := L.ends_live D.ends.mem.2
  have e := before_site h
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,ha,b,hb,eq⟩ := (mem_filter.mp D.pair).2
    rw [eq]
    exact L.not_cross e U V ha hb H
  · obtain ⟨a,ha,b,hb,eq⟩ := (mem_filter.mp D.second).2
    obtain ⟨B,hB,hb⟩ := mem_biUnion.mp (L.rest_sub i (D.localClass hb))
    rw [eq]
    exact L.not_cross e V hB ha hb H
  obtain ⟨a,ha,b,hb,eq⟩ := (mem_filter.mp D.repair).2
  obtain ⟨B,hB,hb⟩ := mem_biUnion.mp (L.rest_sub i (D.localClass hb))
  rw [eq]
  exact L.not_cross e U hB ha hb H

def original (W : Realized L T) (i : Fin L.m) : Slot L i where
  U := L.U i
  V := L.V i
  C := L.C i
  ends := .inl ⟨rfl,rfl⟩
  localClass := L.C_sub i
  mate := W.plan.a i
  link := W.plan.b i
  swap := W.plan.alt i
  pair := by
    have h := W.plan.pair i
    rw [W.left,W.right] at h
    exact mem_filter.mpr ⟨mem_univ _,h⟩
  second := by
    have h := W.plan.second i
    rw [W.right,W.principal] at h
    exact mem_filter.mpr ⟨mem_univ _,h⟩
  repair := (W.repair i).1
  cheapMate := (W.prices i).1.2
  cheapLink := (W.prices i).2.1.2

def saving := both (1 - ∑ e ∈ cutEdges D.U \ betweenEdges D.U D.C, x e)
    (Spokes.Windows.clipped d D.swap) (Spokes.Windows.clipped d D.mate) (Spokes.Windows.clipped d D.link)

theorem original_save (W : Realized L T) (i : Fin L.m) :
    (original W i).saving = both (W.plan.rate x i)
      (Spokes.Windows.clipped d (W.plan.alt i)) (Spokes.Windows.clipped d (W.plan.a i))
      (Spokes.Windows.clipped d (W.plan.b i)) := by
  rw [Plan.rate,W.left,W.allowed]
  rfl

end Slot
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Slot.safe
#print axioms Reservations.Assembly.Discount.Cutoff.Slot.original_save
