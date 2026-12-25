import Reservations.PathAdvanceFlipInterval

/-!
# Sharing a far tip between reverse estimates

The peer of one interval cannot lie inside a second interval
ending at the same tip. The closed segment would have to contain
its claiming neighbor, contrary to the open route.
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

namespace BranchBatch.TracePlan.ReturnPlan
variable {M : q.BranchBatch H T J} {A : M.TracePlan} (B : A.ReturnPlan)

theorem support_sub (hu : U ∈ A.reversals) : B.support U ⊆ J ∩ q.ordinary :=
  insert_subset (A.reverse hu).owner (B.segment U hu).inside

theorem far_mem (hu : U ∈ A.reversals) : B.far U ∈ J := (B.segment U hu).tip

theorem other_center (hu : U ∈ A.reversals) (hv : V ∈ A.reversals)
    (h : B.far V = B.far U) (ne : U ≠ V) : A.peer U ≠ A.peer V := by
  intro eq
  have s := B.segment U hu
  have t : q.TwinSegment J (A.peer V) V (B.far U) (B.inside V) := h ▸ B.segment V hv
  have b : q.TraceDirection H T J (A.peer U) V := eq.symm ▸ A.reverse hv
  exact ne ((A.reverse hu).same_side b s.supported s.not_start t.not_start s.apart)

theorem not_inside (hu : U ∈ A.reversals) (hv : V ∈ A.reversals)
    (h : B.far V = B.far U) : A.peer U ∉ B.inside V := by
  intro inside
  have a := A.reverse hu
  have s := B.segment U hu
  have uc := M.trace_sub (mem_filter.mp hu).1
  have near := q.usable_neighbors (q.blocks.sub _ (mem_filter.mp M.path.rel.1).1) _ a.usable_link
  rcases mem_insert.mp ((B.segment V hv).closed (A.peer U) inside near) with eq|alt
  · exact (B.via V hv _ inside).2.2.2 (eq ▸ uc)
  rcases mem_insert.mp alt with eq|um
  · exact s.not_start (eq.trans h).symm
  exact (mem_sdiff.mp (B.free V hv um)).2 (mem_filter.mp uc).1

theorem disjoint_far (hu : U ∈ A.reversals) (hv : V ∈ A.reversals)
    (h : B.far V = B.far U) (ne : U ≠ V) : Disjoint (B.support U) (B.support V) :=
  (A.reverse hu).disjoint_at (B.segment U hu) (A.reverse hv) (h ▸ B.segment V hv)
    (B.other_center hu hv h ne) (B.not_inside hu hv h) (B.not_inside hv hu h.symm)

theorem far_joint (zero : q.cycles J = 0) (hu : U ∈ A.reversals) (hv : V ∈ A.reversals)
    (h : B.far V = B.far U) (hne : U ≠ V) (hx : x ∈ subtourLP n) :
    B.cost U + B.cost V ≤ unitVa x (B.far U) := by
  unfold cost
  rw [h]
  exact (A.reverse hu).common_debit (B.segment U hu) (A.reverse hv)
    (h ▸ B.segment V hv) zero (B.clear U hu) hx (M.trace_iso (mem_filter.mp hu).1)
    (B.disjoint_far hu hv h hne)

theorem far_hit (hu : U ∈ A.reversals) :
    ∃ W ∈ B.support U, (core R.graph J).Adj W (B.far U) :=
  (A.reverse hu).tip_hit (B.segment U hu)

theorem hits_le (zero : q.cycles J = 0) (hz : Z ∈ J) :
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
  · rw [← q.ordinary_degree (mem_filter.mp M.path.rel.1).1 hz h]
    exact card_le_card_of_injOn w (fun U hu => mem_usable.mpr
      ⟨(mem_inter.mp (ho U hu)).1,(ha U hu).symm⟩) inj
  have ht := mem_sdiff.mpr ⟨hz,h⟩
  have single : L.card ≤ 1 := by
    refine card_le_one.mpr fun U hu V hv => inj hu hv ?_
    have clear : ¬q.barrier H T J Z :=
      (mem_filter.mp hu).2 ▸ B.clear U (mem_filter.mp hu).1
    exact M.path.unblocked_end zero clear ht (ho U hu) (ho V hv) (ha U hu) (ha V hv)
  exact single.trans (by decide)

end BranchBatch.TracePlan.ReturnPlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.ReturnPlan.hits_le
