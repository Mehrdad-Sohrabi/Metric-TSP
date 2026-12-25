import Reservations.PathTodayBoundary
import Reservations.PathTrialEdges

/-! # One representative edge for each suppressed string

The representative is untested whenever possible. Among those edges
we prefer one incident to a maximum-loss ordinary end. A maximum end
whose rim edges are all tested needs no exchange to release its loss.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)} {U V W : Piece n}
  {H T F : Labels q.final.card} {e p : Label q.final.card}

structure RimSelection (q : Schedule R R.children) (J : Finset (Piece n))
    (T : Labels q.final.card) where
  pick : Finset (Piece n) → Label q.final.card
  source : Finset (Piece n) → Piece n
  mem : ∀ A ∈ q.strings J, pick A ∈ q.rimLinks J A
  endpoint : ∀ A ∈ q.strings J, source A ∈ q.stringOrdEnds J A
  largest : ∀ A ∈ q.strings J, q.loss (source A) = q.stringEndMax J A
  untested : ∀ A ∈ q.strings J, ∀ e ∈ q.rimLinks J A, e ∉ q.trialEdges T J →
    pick A ∉ q.trialEdges T J
  touches : ∀ A ∈ q.strings J, ∀ e ∈ q.rimLinks J A, e ∉ q.trialEdges T J →
    source A ∈ Sym2.map q.U e → source A ∈ Sym2.map q.U (pick A)

namespace RimSelection
variable (L : q.RimSelection J T)

def E := (q.strings J).image L.pick
def base := q.heavyPool J \ L.E
def fixed := L.E ∩ q.trialEdges T J

def string (e : Label q.final.card) : Finset (Piece n) :=
  if h : ∃ A ∈ q.strings J, L.pick A = e then h.choose else ∅

def M (e : Label q.final.card) := q.stringEndMax J (L.string e)
def X (e : Label q.final.card) := q.stringEndSum J (L.string e)

theorem pick_inj (hj : q.relevant J) : Set.InjOn L.pick (↑(q.strings J) : Set (Finset (Piece n))) := by
  intro A ha B hb eq
  by_contra ne
  exact disjoint_left.mp (q.stringEdges_disjoint hj.1 ha hb ne)
    (mem_sdiff.mp (L.mem A ha)).1 (eq.symm ▸ (mem_sdiff.mp (L.mem B hb)).1)

theorem pick_mem (ha : A ∈ q.strings J) : L.pick A ∈ L.E :=
  mem_image_of_mem _ ha

theorem string_pick (hj : q.relevant J) (ha : A ∈ q.strings J) : L.string (L.pick A) = A := by
  have h : ∃ B ∈ q.strings J, L.pick B = L.pick A := ⟨A,ha,rfl⟩
  rw [string,dif_pos h]
  exact L.pick_inj hj h.choose_spec.1 ha h.choose_spec.2

theorem string_mem (hj : q.relevant J) (he : e ∈ L.E) : L.string e ∈ q.strings J := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp he
  rwa [L.string_pick hj ha]

theorem pick_string (hj : q.relevant J) (he : e ∈ L.E) : L.pick (L.string e) = e := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp he
  rw [L.string_pick hj ha]

theorem E_sub : L.E ⊆ q.heavyPool J :=
  image_subset_iff.mpr fun A ha => (mem_filter.mp (mem_sdiff.mp (L.mem A ha)).1).1

theorem base_union : L.base ∪ L.E = q.heavyPool J := sdiff_union_of_subset L.E_sub

theorem base_disjoint : Disjoint L.base L.E :=
  disjoint_left.mpr fun _ he hn => (mem_sdiff.mp he).2 hn

theorem inside : q.insideLinks J ⊆ L.base := by
  intro e he
  refine mem_sdiff.mpr ⟨(mem_filter.mp he).1,?_⟩
  intro hit
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hit
  exact (mem_sdiff.mp (L.mem A ha)).2 he

theorem unique_pick (hj : q.relevant J) (ha : A ∈ q.strings J)
    (he : e ∈ q.stringEdges J A) (hit : e ∈ L.E) : e = L.pick A := by
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hit
  have eq : A = B := by
    by_contra ne
    exact disjoint_left.mp (q.stringEdges_disjoint hj.1 ha hb ne) he
      (mem_sdiff.mp (L.mem B hb)).1
  rw [eq]

end RimSelection
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.RimSelection.pick_inj
#print axioms Reservations.Bands.Region.Schedule.RimSelection.unique_pick
