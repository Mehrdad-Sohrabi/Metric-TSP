import Reservations.Moderate
import Reservations.PathCandidates
import Reservations.HighLinks

/-!
# Constructing candidate data from the price grid

The original threshold components supply all cheap internal paths.
After deleting a nonarticulation of the region graph, a path on the
remaining children lifts to a path in the physical graph of eligible
repair labels. In particular the repair hypotheses used by the exterior
analysis need no independent graph certificates.
-/
noncomputable section
namespace Reservations.Bands
open Finset TSPGap RecursiveTSP.Price RecursiveTSP.Price.Exposure
open Exterior.Exchange Exterior.Trees
open scoped Classical
set_option maxHeartbeats 1700000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
    {A B U : Piece n} {i : ℤ}

theorem Cell.available (h : d.Cell i A) : Available c (d.s i) A := by
  intro a ha b hb
  obtain ⟨p⟩ := h.reach ha hb
  clear hb
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w huv rest ih =>
    have hv := h.absorb ha huv.reachable
    have he : s(u,v) ∈ d.F i := (edgeGraph_adj.mp huv).1
    refine SimpleGraph.Reachable.trans ?_ (ih hv)
    apply SimpleGraph.Adj.reachable
    exact edgeGraph_adj.mpr ⟨mem_filter.mpr
      ⟨mem_internalEdges_pair.mpr ⟨huv.ne,ha,hv⟩,(mem_filter.mp he).2.le⟩,huv.ne⟩

namespace Region
theorem proper (R : Region d) (hu : U ∈ R.children) : (R.P \ U).Nonempty := by
  obtain ⟨h,hs⟩ := R.mem_children.mp hu
  by_contra hn
  have eq : R.P = U := Subset.antisymm (sdiff_eq_empty_iff_subset.mp
    (not_nonempty_iff_eq_empty.mp hn)) hs
  exact R.not_lower le_rfl (eq.symm ▸ h)

theorem lift_piece (R : Region d) (hu : U ∈ R.children) (ha : A ∈ R.children.erase U) :
    A ⊆ R.P \ U ∧
    ∀ a ∈ A, ∀ b ∈ A, (edgeGraph (Exterior.Exchange.cheap c (d.s (R.level+1)) (R.P \ U))).Reachable a b := by
  obtain ⟨ne,ha⟩ := mem_erase.mp ha
  obtain ⟨hcell,hp⟩ := R.mem_children.mp ha
  have sub : A ⊆ R.P \ U := fun v hv =>
    mem_sdiff.mpr ⟨hp hv,fun h => disjoint_left.mp (R.children_disjoint ha hu ne) hv h⟩
  refine ⟨sub,fun a ha b hb => (hcell.available a ha b hb).mono (edgeGraph_mono ?_)⟩
  intro e he
  obtain ⟨hi,hc⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨internalEdges_mono sub hi,hc.trans (d.monotone (by omega))⟩

theorem lift_path (R : Region d) (hu : U ∈ R.children)
    (ha : A ∈ R.children.erase U)
    (hr : (remaining R.graph (R.children.erase U)).Reachable A B) :
    ∀ a ∈ A, ∀ b ∈ B, (edgeGraph (Exterior.Exchange.cheap c (d.s (R.level+1)) (R.P \ U))).Reachable a b := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact (R.lift_piece hu ha).2
  | @cons X Y Z h rest ih =>
    intro a hA b hB
    obtain ⟨e,he⟩ := h.1.2
    obtain ⟨hxy,he⟩ := mem_inter.mp he
    obtain ⟨u,hu',v,hv',rfl⟩ := (mem_filter.mp hxy).2
    have subX := (R.lift_piece hu h.2.1).1
    have subY := (R.lift_piece hu h.2.2).1
    have ne : u ≠ v := fun h' => (mem_filter.mp (mem_filter.mp he).1).2 (Sym2.mk_isDiag_iff.mpr h')
    have edge : (edgeGraph (Exterior.Exchange.cheap c (d.s (R.level+1)) (R.P \ U))).Adj u v :=
      edgeGraph_adj.mpr ⟨mem_filter.mpr ⟨mem_internalEdges_pair.mpr
        ⟨ne,subX hu',subY hv'⟩,(mem_filter.mp he).2.le⟩,ne⟩
    exact ((R.lift_piece hu ha).2 a hA u hu').trans
      (edge.reachable.trans (ih h.2.2 v hv' b hB))

theorem repair_available (R : Region d) (hu : U ∈ R.children)
    (hc : Residual.connectedOn R.graph (R.children.erase U)) :
    Available c ((1+(Column.rho:ℝ))*R.price) (R.P \ U) := by
  have hprice : (1+(Column.rho:ℝ))*R.price = d.s (R.level+1) := by
    rw [Region.price,d.succ]
    norm_num [Column.rho]
  rw [hprice]
  have find (a) (ha : a ∈ R.P \ U) : ∃ A ∈ R.children.erase U, a ∈ A := by
    obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
    obtain ⟨A,hA,h⟩ := R.children_cover ha
    exact ⟨A,mem_erase.mpr ⟨fun e => hn (e ▸ h),hA⟩,h⟩
  intro a ha b hb
  obtain ⟨A,hA,ha⟩ := find a ha
  obtain ⟨B,hB,hb⟩ := find b hb
  exact R.lift_path hu hA (hc A hA B hB) a ha b hb

theorem floors (R : Region d) (hu : U ∈ R.children) :
    ∀ e ∈ inner R.P U, R.price ≤ c e := by
  obtain ⟨hcell,hsub⟩ := R.mem_children.mp hu
  rw [inner_eq hsub]
  exact fun _ he => hcell.price disjoint_sdiff_self_right he

end Region
end Reservations.Bands
