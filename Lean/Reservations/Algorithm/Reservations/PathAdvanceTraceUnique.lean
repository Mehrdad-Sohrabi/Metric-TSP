import Reservations.PathAdvanceTraceTree

/-!
# Uniqueness of a source in one direction at a stop

Two traces entering a vertex through the same tree branch must merge.
At the first interior vertex the third branch would require a third
usable edge. Hence the sources coincide.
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

namespace BranchBatch
variable (M : q.BranchBatch H T J)

theorem claimant_sub : M.claimants ⊆ J ∩ q.ordinary :=
  (filter_subset _ _).trans M.sub

theorem claimant_away (hu : U ∈ M.claimants) : U ∈ J \ q.isolates J :=
  mem_sdiff.mpr ⟨(mem_inter.mp (M.claimant_sub hu)).1,fun h =>
    (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_inter.mp (M.claimant_sub hu)).2⟩

def OpenTrace (U Z : Piece n) : Prop :=
  U ∈ M.claimants ∧ Z ∈ J \ q.isolates J ∧
    ∀ V, StrictlyBetween (q.indexed T) J U Z V →
      V ∈ q.ordinary ∧ ¬q.MainContact H T J V ∧ V ∉ M.claimants

variable {M}

theorem OpenTrace.shorten (s : M.OpenTrace U Z)
    (w : StrictlyBetween (q.indexed T) J U Z W) : M.OpenTrace U W := by
  refine ⟨s.1,mem_sdiff.mpr ⟨w.1,fun h =>
    (mem_sdiff.mp (mem_filter.mp h).1).2 (s.2.2 W w).1⟩,?_⟩
  intro V v
  exact s.2.2 V (w.before M.path.tree_connected (mem_sdiff.mp (M.claimant_away s.1)).1 v)

theorem OpenTrace.next_side (s : M.OpenTrace U Z) (t : M.OpenTrace V Z)
    (w : StrictlyBetween (q.indexed T) J U Z W)
    (w' : StrictlyBetween (q.indexed T) J V Z W) (zw : (q.indexed T).Adj Z W) :
    (remaining (q.indexed T) (J.erase W)).Reachable U V := by
  obtain ⟨wo,main,_⟩ := s.2.2 W w
  have we := (s.shorten w).2.1
  have uj := (mem_sdiff.mp (M.claimant_away s.1)).1
  have vj := (mem_sdiff.mp (M.claimant_away t.1)).1
  obtain ⟨A,_,wa,r⟩ := neighbor_of_reachable (q.indexed T) J (mem_erase.mpr ⟨w.2.1.symm,uj⟩)
    (M.path.tree_connected U uj W w.1)
  obtain ⟨B,_,wb,r'⟩ := neighbor_of_reachable (q.indexed T) J (mem_erase.mpr ⟨w'.2.1.symm,vj⟩)
    (M.path.tree_connected V vj W w.1)
  have ha := q.basis_core M.path.rel.1 M.path.base
    (M.path.nonisolate_link we main wa (mem_sdiff.mp (M.claimant_away s.1)).2 r)
  have hb := q.basis_core M.path.rel.1 M.path.base
    (M.path.nonisolate_link we main wb (mem_sdiff.mp (M.claimant_away t.1)).2 r')
  have hz := q.basis_core M.path.rel.1 M.path.base
    (M.path.nonisolate_link we main zw.symm (mem_sdiff.mp s.2.1).2 (.refl Z))
  have az : A ≠ Z := fun h => w.2.2.2 (h ▸ r)
  have bz : B ≠ Z := fun h => w'.2.2.2 (h ▸ r')
  have pair : usable R.graph J W = {A,Z} := by
    refine (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hz)) ?_).symm
    rw [q.ordinary_degree (mem_filter.mp M.path.rel.1).1 w.1 wo,card_pair az]
  rw [pair,mem_insert,mem_singleton] at hb
  have eq := hb.resolve_right bz
  subst B
  exact r.trans r'.symm

theorem OpenTrace.unique {Z : Piece n} (s : M.OpenTrace U Z) (t : M.OpenTrace V Z)
    (uz : U ≠ Z) (vz : V ≠ Z)
    (same : (remaining (q.indexed T) (J.erase Z)).Reachable U V) : U = V := by
  have uj := (mem_sdiff.mp (M.claimant_away s.1)).1
  have vj := (mem_sdiff.mp (M.claimant_away t.1)).1
  have zj := (mem_sdiff.mp s.2.1).1
  obtain ⟨W,hw,zw,r⟩ := neighbor_of_reachable (q.indexed T) J (mem_erase.mpr ⟨uz,uj⟩)
    (M.path.tree_connected U uj Z zj)
  have r' := same.symm.trans r
  have acy := q.indexed_forest M.path.tree.acyclic
  have wj := (mem_erase.mp hw).2
  by_cases uw : U = W
  · by_contra uv
    have vw : V ≠ W := fun h => uv (uw.trans h.symm)
    have inside := (StrictlyBetween.first acy zw wj (mem_erase.mpr ⟨vw,vj⟩) r'.symm).flip
    exact (t.2.2 W inside).2.2 (uw ▸ s.1)
  have w := (StrictlyBetween.first acy zw wj (mem_erase.mpr ⟨uw,uj⟩) r.symm).flip
  have vw : V ≠ W := fun h => (s.2.2 W w).2.2 (h ▸ t.1)
  have w' := (StrictlyBetween.first acy zw wj (mem_erase.mpr ⟨vw,vj⟩) r'.symm).flip
  have dec := w.closer M.path.tree_connected uj
  exact OpenTrace.unique (s.shorten w) (t.shorten w') uw vw (s.next_side t w w' zw)
termination_by (cluster (q.indexed T) (J.erase Z) U).card
decreasing_by exact dec

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.OpenTrace.unique
