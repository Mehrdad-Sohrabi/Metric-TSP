import Reservations.PathAdvanceTraceClipped

/-!
# A double with an unpaid pendant has two ordinary sides

The routes of the two single senders reach the double through distinct
retained ordinary neighbors. Both available directions are occupied.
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

namespace BranchBatch.Pressed
variable {M : q.BranchBatch H T J} (h : M.Pressed U W)
include h

theorem regular : U ∈ J ∩ q.ordinary := M.sub (M.double_sub h.host)
theorem owns : W ∈ q.pendantSet H T J U := by rw [h.sole]; simp

theorem terminal_mem : W ∈ J.erase U :=
  mem_erase.mpr ⟨fun eq => (mem_sdiff.mp (mem_filter.mp h.terminal).1).2
    (eq ▸ (mem_inter.mp h.regular).2),(mem_sdiff.mp (mem_filter.mp h.terminal).1).1⟩

theorem sender_ne (hv : V ∈ M.traceSenders W) : V ≠ U := by
  intro eq
  subst V
  exact (mem_sdiff.mp h.host).2 (mem_sdiff.mp (mem_filter.mp hv).1).1

theorem incoming (hv : V ∈ M.traceSenders W) :
    ∃ X ∈ usable R.graph J U, X ∈ q.ordinary ∧
      (remaining (q.indexed T) (J.erase U)).Reachable V X := by
  obtain ⟨s,good⟩ := M.sender_approach h.terminal h.owns hv
  have vi := M.claimant_away s.1
  have vj := (mem_sdiff.mp vi).1
  obtain ⟨X,hx,ux,r⟩ := neighbor_of_reachable (q.indexed T) J
    (mem_erase.mpr ⟨h.sender_ne hv,vj⟩) (M.path.tree_connected V vj U (mem_inter.mp h.regular).1)
  have heavy := M.path.nonisolate_link s.2.1 (fun m => good (.inl m)) ux (mem_sdiff.mp vi).2 r
  refine ⟨X,q.basis_core M.path.rel.1 M.path.base heavy,?_,r⟩
  by_cases eq : V = X
  · exact eq ▸ (M.clean_claim s.1).1
  have x := (StrictlyBetween.first (q.indexed_forest M.path.tree.acyclic) ux
    (mem_erase.mp hx).2 (mem_erase.mpr ⟨eq,vj⟩) r.symm).flip
  exact (s.2.2 X x).1

theorem ordinary_sides (ha : (q.indexed H).Adj U X) : X ∈ q.ordinary := by
  obtain ⟨V,Y,ne,eq⟩ := card_eq_two.mp h.two
  have hv : V ∈ M.traceSenders W := by rw [eq]; simp
  have hy : Y ∈ M.traceSenders W := by rw [eq]; simp
  obtain ⟨A,ha',ao,va⟩ := h.incoming hv
  obtain ⟨B,hb,bo,yb⟩ := h.incoming hy
  have diff : A ≠ B := by
    intro alike
    subst B
    exact ne ((M.sender_approach h.terminal h.owns hv).1.unique
      (M.sender_approach h.terminal h.owns hy).1 (h.sender_ne hv) (h.sender_ne hy)
      (va.trans yb.symm))
  have pair : usable R.graph J U = {A,B} := by
    refine (eq_of_subset_of_card_le (insert_subset ha' (singleton_subset_iff.mpr hb)) ?_).symm
    rw [q.ordinary_degree (mem_filter.mp M.path.rel.1).1 (mem_inter.mp h.regular).1
      (mem_inter.mp h.regular).2,card_pair diff]
  have x := q.basis_core M.path.rel.1 M.path.base ha
  rw [pair,mem_insert,mem_singleton] at x
  rcases x with rfl|rfl
  · exact ao
  exact bo

theorem choices (hv : V ∈ M.traceSenders W) : q.SecondChord J U W V := by
  have vc := M.trace_sub (mem_filter.mp hv).1
  obtain ⟨_,e,he,ok⟩ := mem_filter.mp vc
  obtain ⟨Z,hz,vz⟩ := (M.assigned he).chord ok
  have ne := h.sender_ne hv
  exact ⟨M.claimant_sub vc,ne,(mem_filter.mp hv).2,Z,q.pendantSet_sub hz,fun eq =>
    disjoint_left.mp (q.pendantSet_disjoint ne) (eq ▸ hz) h.owns,vz⟩

end BranchBatch.Pressed
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.Pressed.ordinary_sides
