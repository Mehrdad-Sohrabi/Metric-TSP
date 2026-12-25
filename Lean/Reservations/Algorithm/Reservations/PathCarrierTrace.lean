import Reservations.PathCarrierSet

/-!
# Claim (path:token), tracing every blocked witness to its payer

Divide the retained labels into marked and unmarked multisets. A
blocked final child with no incoming unmarked label must have an
actual marked label from a strictly higher level. The statement
permits arbitrary reservation edits at all levels.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic Route
set_option maxHeartbeats 3200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)} (a : Played P W)

structure Tracking where
  keep : d.Region → Edges n
  paid : ∀ R, keep R ≤ (a.reply.kit R (a.pairs.earlier R)).1

def Tracking.empty : a.Tracking := ⟨fun _ => 0,fun _ => by simp⟩

theorem routed (R) : (L.localPlan R).Routed (a.prior R) (a.pairs.kit R)
    (a.reply.kit R (a.pairs.earlier R)) := ⟨(a.pairs.mark R).opened,a.reply.final R _⟩

namespace Tracking
variable {a} (t : a.Tracking)

def tracked (R) := a.pairs.tracked R + t.keep R

def unmarked (R) := ((a.pairs.kit R).1 - a.pairs.tracked R) +
  ((a.reply.kit R (a.pairs.earlier R)).1 - t.keep R)

def fixed := ∑ R, t.unmarked R

def load (U : Piece n) := crossings U t.fixed

def carriers (R : d.Region) := R.children.filter fun U => 0 < t.load U

theorem partition (R) :
    t.unmarked R + t.tracked R = (a.pairs.answer a.reply R).packet.1 := by
  rw [unmarked,tracked,add_add_add_comm,tsub_add_cancel_of_le (a.pairs.mark R).inside,
    tsub_add_cancel_of_le (t.paid R)]
  rfl

theorem internal {e} (he : e ∈ t.unmarked R) : Internal R.children e :=
  (a.routed R).kept (show e ∈ (a.pairs.answer a.reply R).packet.1 from by
    rw [← t.partition];exact Multiset.mem_add.mpr (.inl he))

theorem carries {S : d.Region} {e : Label n} {U} (hu : U ∈ R.children)
    (he : e ∈ t.unmarked S) (hc : e ∈ cutEdges U) : U ∈ t.carriers R := by
  have hf : e ∈ t.fixed := Multiset.mem_sum.mpr ⟨S,mem_univ _,he⟩
  refine mem_filter.mpr ⟨hu,?_⟩
  have hm : e ∈ t.fixed.filter (fun i => i ∈ cutEdges U) := Multiset.mem_filter.mpr ⟨hf,hc⟩
  exact Multiset.card_pos.mpr (by intro h; rw [h] at hm; simp at hm)

theorem outside {U} (hu : U ∈ a.blocked R \ t.carriers R) :
    ∃ S : d.Region, R.level < S.level ∧ ∃ e ∈ t.tracked S, e ∈ cutEdges U := by
  obtain ⟨hu,hout⟩ := mem_sdiff.mp hu
  obtain ⟨ho,hn⟩ := (a.dirs R).blocked_info (a.pairs.earlier R) hu
  have hv := (L.localPlan R).ordinary_final ho
  have hc := (L.localPlan R).final_sub hv
  have hit : ∃ e ∈ a.pairs.earlier R, e ∈ cutEdges U := by
    by_contra! h
    exact hn (by rw [Route.quiet h];exact Even.zero)
  obtain ⟨e,he,hcross⟩ := hit
  rcases Multiset.mem_add.mp he with he|he
  · obtain ⟨S,_,hl,hs,h⟩ := a.closed.1 R e he
    have strict : R.level < S.level := hl.lt_of_ne (fun eq =>
      (smaller_flat hc hs eq.ge).no_cross ((a.routed S).contained h) hcross)
    rw [← t.partition S] at h
    exact ⟨S,strict,e,(Multiset.mem_add.mp h).resolve_left
      (fun h' => hout (t.carries hc h' hcross)),hcross⟩
  exfalso
  have h : e ∈ (a.pairs.kit R).1 - a.pairs.tracked R := by
    have hi := (a.pairs.mark R).inside
    have he' := he
    rw [← tsub_add_cancel_of_le hi] at he'
    exact (Multiset.mem_add.mp he').resolve_right (fun m => a.pairs.tracked_quiet hv m hcross)
  exact hout (t.carries (S := R) hc (Multiset.mem_add.mpr (.inl h)) hcross)

end Tracking
end Reservations.Grid.PriceFamily.Played
