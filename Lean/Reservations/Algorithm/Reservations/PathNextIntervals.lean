import Reservations.PathNextFund

/-!
# §6.7. Simultaneous intervals for the single-owner remainders

Retain one edge at every owner whose total deficit is bounded by
that edge's deficit. None of the chosen intervals can contain another
owner. At a common tip the intervals have disjoint supports.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace MissBatch
variable (M : q.MissBatch H T J)

structure Intervals where
  link : Piece n → Label q.final.card
  far : Piece n → Piece n
  inside : Piece n → Finset (Piece n)
  member : ∀ U ∈ M.singles, link U ∈ M.fiber U
  payment : ∀ U ∈ M.singles,
    M.due U ≤ face x U (M.tip (link U))-surcharge x (M.tip (link U))-q.loss U
  segment : ∀ U ∈ M.singles, q.TwinSegment J U (M.tip (link U)) (far U) (inside U)
  outside : ∀ U ∈ M.singles, M.tip (link U) ∉ inside U

theorem has_intervals : Nonempty M.Intervals := by
  obtain ⟨U,hu⟩ := M.path.g.rel.2.1
  obtain ⟨i,_⟩ := q.U_onto (q.ordinary_final (mem_inter.mp hu).2)
  let _ : Nonempty (Label q.final.card) := ⟨s(i,i)⟩
  choose! l hl hp using fun U (hu : U ∈ M.singles) => (show
    ∃ e ∈ M.fiber U, M.due U ≤ face x U (M.tip e)-surcharge x (M.tip e)-q.loss U from
    (mem_filter.mp hu).2)
  choose! z I hI hno using fun U (hu : U ∈ M.singles) =>
    (M.assigned (hl U hu)).toArrowMiss.segment
  exact ⟨l,z,I,hl,hp,hI,hno⟩

namespace Intervals
variable {M} (A : M.Intervals)
def cost (U) := q.tipDebit (insert U (A.inside U)) (A.far U)
def support (U) := insert U (A.inside U)

theorem arrow (hu : U ∈ M.singles) :
    q.ArrowMiss H T J (A.link U) U (M.tip (A.link U)) :=
  (M.assigned (A.member U hu)).toArrowMiss

theorem support_sub (hu : U ∈ M.singles) : A.support U ⊆ J ∩ q.ordinary :=
  insert_subset (M.sub (M.single_sub hu)) (A.segment U hu).inside

theorem inside_free (hu : U ∈ M.singles) : A.inside U ⊆ M.free := by
  intro V hv
  refine mem_sdiff.mpr ⟨(A.segment U hu).inside hv,?_⟩
  intro h
  obtain ⟨e,he⟩ := (mem_filter.mp h).2
  exact (M.assigned he).toArrowMiss.not_inside (A.arrow hu) (A.segment U hu) hv

theorem disjoint_far (hu : U ∈ M.singles) (hv : V ∈ M.singles)
    (h : A.far V = A.far U) (hne : U ≠ V) : Disjoint (A.support U) (A.support V) :=
  (A.arrow hu).disjoint_at (A.segment U hu) (A.arrow hv) (h ▸ A.segment V hv) hne

theorem far_joint (hu : U ∈ M.singles) (hv : V ∈ M.singles)
    (h : A.far V = A.far U) (hne : U ≠ V) (hx : x ∈ subtourLP n) :
    A.cost U + A.cost V ≤ unitVa x (A.far U) := by
  unfold cost
  rw [h]
  exact (A.arrow hu).common_debit (A.segment U hu) (A.arrow hv)
    (h ▸ A.segment V hv) hx hne

theorem far_mem (hu : U ∈ M.singles) : A.far U ∈ J := (A.segment U hu).tip

theorem far_hit (hu : U ∈ M.singles) :
    ∃ W ∈ A.support U, (core R.graph J).Adj W (A.far U) :=
  (A.arrow hu).tip_hit (A.segment U hu)

theorem hits_le (hz : Z ∈ J) :
    (M.singles.filter fun U => A.far U = Z).card ≤ 2 := by
  let L := M.singles.filter fun U => A.far U = Z
  choose! w hw hp using fun U (hu : U ∈ M.singles) => A.far_hit hu
  have ha (U) (hu : U ∈ L) : (core R.graph J).Adj (w U) Z :=
    (mem_filter.mp hu).2 ▸ hp U (mem_filter.mp hu).1
  have ho (U) (hu : U ∈ L) : w U ∈ J ∩ q.ordinary :=
    A.support_sub (mem_filter.mp hu).1 (hw U (mem_filter.mp hu).1)
  have inj : Set.InjOn w L := by
    intro U hu V hv he
    obtain ⟨hu,e₁⟩ := mem_filter.mp hu
    obtain ⟨hv,e₂⟩ := mem_filter.mp hv
    by_contra hn
    exact disjoint_left.mp (A.disjoint_far hu hv (e₂.trans e₁.symm) hn)
      (hw U hu) (he ▸ hw V hv)
  by_cases h : Z ∈ q.ordinary
  · rw [← q.ordinary_degree (mem_filter.mp M.path.g.rel.1).1 hz h]
    exact card_le_card_of_injOn w (fun U hu => mem_usable.mpr
      ⟨(mem_inter.mp (ho U hu)).1,(ha U hu).symm⟩) inj
  have ht := mem_sdiff.mpr ⟨hz,h⟩
  have single : L.card ≤ 1 := by
    refine card_le_one.mpr fun U hu V hv => inj hu hv ?_
    exact M.path.unique_end (directed_mem.mpr ⟨ho U hu,ht,ha U hu⟩)
      (directed_mem.mpr ⟨ho V hv,ht,ha V hv⟩)
  exact single.trans (by decide)

end Intervals
end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.Intervals.hits_le
