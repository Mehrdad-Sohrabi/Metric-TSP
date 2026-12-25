import Reservations.PathAdvanceTraceBase

/-!
# The open tree path between two nonisolates

A vertex strictly between two endpoints is detected by loss of
connectivity after deleting that vertex. At an ordinary vertex without
a main contact the two path directions are retained heavy links.
Closing the path by an edge then confines every neighbor to the path.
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
variable {G : SimpleGraph (Piece n)}

def StrictlyBetween (G : SimpleGraph (Piece n)) (J : Finset (Piece n)) (U Z V : Piece n) :=
  V ∈ J ∧ V ≠ U ∧ V ≠ Z ∧ ¬(remaining G (J.erase V)).Reachable U Z

namespace StrictlyBetween
variable (v : StrictlyBetween G J U Z V)
include v

theorem flip : StrictlyBetween G J Z U V :=
  ⟨v.1,v.2.2.1,v.2.1,fun h => v.2.2.2 h.symm⟩

theorem reached
    (reach : (remaining G (J.erase W)).Reachable U Z) :
    (remaining G (J.erase W)).Reachable U V := by
  by_contra miss
  have h : (remaining G (J.erase V)).Reachable U Z ∧
      (remaining G (J.erase W)).Reachable U Z := by
    refine propagate_reachable reach (fun D =>
      (remaining G (J.erase V)).Reachable U D ∧ (remaining G (J.erase W)).Reachable U D)
      ⟨.refl _,.refl _⟩ ?_
    intro A B pair adj
    have step := pair.2.trans adj.reachable
    have a : A ∈ J.erase V :=
      mem_erase.mpr ⟨fun h => miss (h ▸ pair.2),(mem_erase.mp adj.2.1).2⟩
    have b : B ∈ J.erase V :=
      mem_erase.mpr ⟨fun h => miss (h ▸ step),(mem_erase.mp adj.2.2).2⟩
    exact ⟨pair.1.trans (Adj.reachable (show (remaining G (J.erase V)).Adj A B from
      ⟨adj.1,a,b⟩)),step⟩
  exact v.2.2.2 h.1

omit v in
theorem first (acy : G.IsAcyclic) (uv : G.Adj U V) (vj : V ∈ J)
    (zv : Z ∈ J.erase V) (route : (remaining G (J.erase U)).Reachable V Z) :
    StrictlyBetween G J U Z V := by
  refine ⟨vj,uv.ne.symm,(mem_erase.mp zv).1.symm,?_⟩
  intro h
  have zu : Z ≠ U := by
    have last := propagate_reachable route (fun D => D ∈ J.erase U)
      (mem_erase.mpr ⟨uv.ne.symm,vj⟩) (fun _ _ _ adj => adj.2.2)
    exact (mem_erase.mp last).1
  obtain ⟨A,ha,va,r⟩ := neighbor_of_reachable G (J.erase U)
    (mem_erase.mpr ⟨(mem_erase.mp zv).1,mem_erase.mpr ⟨zu,(mem_erase.mp zv).2⟩⟩) route.symm
  exact forest_split acy uv.symm va (mem_erase.mp (mem_erase.mp ha).2).1.symm
    (h.trans (r.mono (remaining_mono _ (erase_subset_erase _ (erase_subset _ _)))))

end StrictlyBetween

namespace BranchForest
variable (b : q.BranchForest H T J)
include b

theorem inside_step (v : StrictlyBetween (q.indexed T) J U Z V)
    (main : ¬q.MainContact H T J V) (vo : V ∈ q.ordinary)
    (hu : U ∈ J \ q.isolates J) (uw : U ≠ W)
    (reach : (remaining (q.indexed T) (J.erase W)).Reachable U Z) :
    ∃ A ∈ usable R.graph J V,
      (remaining (q.indexed T) ((J.erase V).erase W)).Reachable U A := by
  have uj := (mem_sdiff.mp hu).1
  have h := v.reached reach
  have up := mem_erase.mpr ⟨v.2.1.symm,mem_erase.mpr ⟨uw,uj⟩⟩
  obtain ⟨A,_,va,r⟩ := neighbor_of_reachable (q.indexed T) (J.erase W) up h
  rw [erase_right_comm] at r
  have keep : (q.indexed H).Adj V A := by
    by_contra no
    exact (mem_sdiff.mp hu).2 (q.pendantSet_sub
      (b.extra_branch (mem_inter.mpr ⟨v.1,vo⟩) main va no
        (r.symm.mono (remaining_mono _ (erase_subset _ _)))))
  exact ⟨A,q.basis_core b.rel.1 b.base keep,r⟩

theorem inside_closed (v : StrictlyBetween (q.indexed T) J U Z V)
    (main : ¬q.MainContact H T J V) (vo : V ∈ q.ordinary)
    (hu : U ∈ J \ q.isolates J) (hz : Z ∈ J \ q.isolates J) (uz : R.graph.Adj U Z)
    (wj : W ∈ J) (wu : W ≠ U) (wz : W ≠ Z) (vw : R.graph.Adj V W) :
    StrictlyBetween (q.indexed T) J U Z W := by
  refine ⟨wj,wu,wz,?_⟩
  intro reach
  obtain ⟨A,ha,ua⟩ := b.inside_step v main vo hu wu.symm reach
  obtain ⟨B,hb,zb⟩ := b.inside_step v.flip main vo hz wz.symm reach.symm
  have ne : A ≠ B := by
    intro eq
    subst B
    exact v.2.2.2 ((ua.trans zb.symm).mono (remaining_mono _ (erase_subset _ _)))
  have pair : usable R.graph J V = {A,B} := by
    refine (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb)) ?_).symm
    rw [q.ordinary_degree (mem_filter.mp b.rel.1).1 v.1 vo,card_pair ne]
  let K := (J.erase V).erase W
  have uk : U ∈ K :=
    mem_erase.mpr ⟨wu.symm,mem_erase.mpr ⟨v.2.1.symm,(mem_sdiff.mp hu).1⟩⟩
  have zk : Z ∈ K :=
    mem_erase.mpr ⟨wz.symm,mem_erase.mpr ⟨v.2.2.1.symm,(mem_sdiff.mp hz).1⟩⟩
  have avoid {A X} (xk : X ∈ K) (path : (remaining (q.indexed T) K).Reachable X A) :
      A ≠ W :=
    (mem_erase.mp (propagate_reachable path (fun D => D ∈ K) xk
      (fun _ _ _ step => step.2.2))).1
  have miss : W ∉ usable R.graph J V := by
    rw [pair,mem_insert,mem_singleton]
    exact not_or.mpr ⟨(avoid uk ua).symm,(avoid zk zb).symm⟩
  have link : (remaining R.graph K).Adj U Z := ⟨uz,uk,zk⟩
  exact chord_separates (mem_filter.mp b.rel.1).2 v.1 pair wj vw miss
    ((ua.symm.mono (remaining_le b.block_tree K)).trans
      (link.reachable.trans (zb.mono (remaining_le b.block_tree K))))

end BranchForest
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchForest.inside_closed
