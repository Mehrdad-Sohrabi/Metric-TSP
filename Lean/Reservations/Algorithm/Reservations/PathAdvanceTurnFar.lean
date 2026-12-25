import Reservations.PathAdvanceTurnPole

/-!
# Simultaneous tip credits for the reversed intervals

The indices are forward owners U, while the reverse centers atTip U
may repeat. A repeated center cannot repeat the far endpoint.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace MissBatch.Intervals
variable {M : q.MissBatch H T J} (A : M.Intervals)

theorem revArrow (hu : U ∈ A.reversals) :
    q.ArrowMiss H T J (A.link U) (A.atTip U) U :=
  (M.assigned (A.member U (mem_filter.mp hu).1)).reverse (mem_filter.mp hu).2

structure TurnIntervals where
  far : Piece n → Piece n
  inside : Piece n → Finset (Piece n)
  segment : ∀ U ∈ A.reversals, q.TwinSegment J (A.atTip U) U (far U) (inside U)
  outside : ∀ U ∈ A.reversals, U ∉ inside U

theorem has_turns : Nonempty A.TurnIntervals := by
  choose! z I hI hno using fun U (hu : U ∈ A.reversals) => (A.revArrow hu).segment
  exact ⟨z,I,hI,hno⟩

namespace TurnIntervals
variable {A} (B : A.TurnIntervals)

def cost (U) := q.tipDebit (insert (A.atTip U) (B.inside U)) (B.far U)
def support (U) := insert (A.atTip U) (B.inside U)

theorem support_sub (hu : U ∈ A.reversals) : B.support U ⊆ J ∩ q.ordinary :=
  insert_subset (A.revArrow hu).owner (B.segment U hu).inside

theorem inside_free (hu : U ∈ A.reversals) : B.inside U ⊆ M.free := by
  intro V hv
  refine mem_sdiff.mpr ⟨(B.segment U hu).inside hv,?_⟩
  intro h
  obtain ⟨e,he⟩ := (mem_filter.mp h).2
  exact (M.assigned he).toArrowMiss.not_inside (A.revArrow hu) (B.segment U hu) hv

theorem starts_differ (hu : U ∈ A.reversals) (hv : V ∈ A.reversals)
    (h : B.far V = B.far U) (hne : U ≠ V) : A.atTip U ≠ A.atTip V := by
  intro eq
  have c : V ∈ q.neighbors (A.atTip U) := by
    rw [eq]
    exact q.usable_neighbors (q.blocks.sub _ (mem_filter.mp M.path.g.rel.1).1) _
      (A.revArrow hv).usable_link
  have vs : V ∈ M.singles := (mem_filter.mp hv).1
  have mem := (mem_insert.mp ((B.segment U hu).hits c)).resolve_left hne.symm
  have close := (mem_union.mp mem).resolve_left (mem_sdiff.mp (old_off vs)).2
  have same := (mem_insert.mp close).resolve_right
    (fun hi => (mem_sdiff.mp (B.inside_free hu hi)).2 (M.single_sub vs))
  exact (B.segment V hv).not_start (h.trans same.symm)

theorem disjoint_far (hu : U ∈ A.reversals) (hv : V ∈ A.reversals)
    (h : B.far V = B.far U) (hne : U ≠ V) : Disjoint (B.support U) (B.support V) :=
  (A.revArrow hu).disjoint_at (B.segment U hu) (A.revArrow hv) (h ▸ B.segment V hv) (B.starts_differ hu hv h hne)

theorem far_joint (hu : U ∈ A.reversals) (hv : V ∈ A.reversals)
    (h : B.far V = B.far U) (hne : U ≠ V) (hx : x ∈ subtourLP n) :
    B.cost U + B.cost V ≤ unitVa x (B.far U) := by
  unfold cost
  rw [h]
  exact (A.revArrow hu).common_debit (B.segment U hu) (A.revArrow hv)
    (h ▸ B.segment V hv) hx (B.starts_differ hu hv h hne)

theorem far_mem (hu : U ∈ A.reversals) : B.far U ∈ J := (B.segment U hu).tip

theorem far_hit (hu : U ∈ A.reversals) :
    ∃ W ∈ B.support U, (core R.graph J).Adj W (B.far U) :=
  (A.revArrow hu).tip_hit (B.segment U hu)

theorem hits_le (hz : Z ∈ J) :
    (A.reversals.filter fun U => B.far U = Z).card ≤ 2 := by
  let L := A.reversals.filter fun U => B.far U = Z
  choose! w hw hp using fun U (hu : U ∈ A.reversals) => B.far_hit hu
  have ha (U) (hu : U ∈ L) : (core R.graph J).Adj (w U) Z :=
    (mem_filter.mp hu).2 ▸ hp U (mem_filter.mp hu).1
  have ho (U) (hu : U ∈ L) : w U ∈ J ∩ q.ordinary :=
    B.support_sub (mem_filter.mp hu).1 (hw U (mem_filter.mp hu).1)
  have inj : Set.InjOn w L := by
    intro U hu V hv he
    obtain ⟨hu,e₁⟩ := mem_filter.mp hu
    obtain ⟨hv,e₂⟩ := mem_filter.mp hv
    by_contra hn
    exact disjoint_left.mp (B.disjoint_far hu hv (e₂.trans e₁.symm) hn)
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

theorem far_cap (hx : x ∈ subtourLP n) (hz : Z ∈ J) :
    (∑ U ∈ A.reversals.filter (fun U => B.far U = Z), B.cost U) ≤ unitVa x Z := by
  let L := A.reversals.filter fun U => B.far U = Z
  have h : L.card ≤ 2 := B.hits_le hz
  change (∑ U ∈ L, B.cost U) ≤ _
  rcases (show L.card = 0 ∨ L.card = 1 ∨ L.card = 2 by omega) with hh|hh|hh
  · rw [card_eq_zero.mp hh,sum_empty]
    exact q.unitVa_nn_at hx (q.blocks.sub _ (mem_filter.mp M.path.g.rel.1).1 hz)
  · obtain ⟨U,hu⟩ := card_eq_one.mp hh
    obtain ⟨hU,eq⟩ := mem_filter.mp (show U ∈ L by rw [hu];simp)
    rw [hu,sum_singleton,← eq]
    exact (A.revArrow hU).debit_unit (B.segment U hU) hx
  obtain ⟨U,V,ne,hUV⟩ := card_eq_two.mp hh
  obtain ⟨hU,e₁⟩ := mem_filter.mp (show U ∈ L by rw [hUV];simp)
  obtain ⟨hV,e₂⟩ := mem_filter.mp (show V ∈ L by rw [hUV];simp)
  rw [hUV,sum_pair ne,← e₁]
  exact B.far_joint hU hV (e₂.trans e₁.symm) ne hx

theorem far_total (hx : x ∈ subtourLP n) :
    (∑ U ∈ A.reversals, B.cost U) ≤ q.bridgeCreditAt J := by
  rw [bridgeCreditAt,ite_eq_left (show q.relevant J ∧ q.cycles J = 0 from
    ⟨M.path.g.rel,M.path.zero⟩),← sum_fiberwise_of_maps_to
      (g:=B.far) (fun U hu => B.far_mem (U:=U) hu) B.cost]
  exact sum_le_sum fun _ hz => B.far_cap hx hz

end TurnIntervals
end MissBatch.Intervals
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.Intervals.TurnIntervals.far_total
