import Reservations.PathAdvancePairSavings

/-! # Consecutive simple assignments

Two distinct sources approaching an isolate from the same side cannot
both be foreign to its host. For a pair of adjacent assignments the
incidence identity then pays for the second assignment. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}
namespace BranchBatch.TracePlan
variable {M : q.BranchBatch H T J} (A : M.TracePlan)

theorem no_double_target (hv : V ∈ A.reversals) (hu : A.peer V ∈ M.traceSingles)
    (wi : W ∈ q.isolates J) (uw : W ∈ q.neighbors (A.peer V)) :
    ∀ D ∈ M.traceDoubles, W ∉ q.pendantSet H T J D := by
  intro D hd wd
  have vs := (mem_filter.mp hv).1
  have du := M.sender_approach wi wd (mem_filter.mpr ⟨hu,uw⟩)
  obtain ⟨Z,wz,op,_⟩ := A.reverse_route vs wi uw
  have eq : Z = D := by
    by_contra ne
    exact disjoint_left.mp (q.pendantSet_disjoint ne) wz wd
  subst Z
  have vn : V ≠ D := fun h => (mem_sdiff.mp hd).2 (h ▸ (mem_sdiff.mp vs).1)
  have un : A.peer V ≠ D := fun h => (mem_sdiff.mp hd).2 (h ▸ (mem_sdiff.mp hu).1)
  have a := A.picked vs
  have link : (remaining (q.indexed T) (J.erase D)).Adj V (A.peer V) :=
    ⟨q.indexed_mono M.path.keeps a.adj,mem_erase.mpr ⟨vn,(mem_inter.mp a.owner).1⟩,
      mem_erase.mpr ⟨un,(mem_sdiff.mp (A.peer_away vs)).1⟩⟩
  exact a.adj.ne (op.unique du.1 vn un link.reachable)

theorem adjacent_mass (hx : x ∈ subtourLP n) (hv : V ∈ A.reversals)
    (hu : A.peer V ∈ M.traceSingles) (pos : 0 < M.traceDue V) :
    M.traceDue (A.peer V) ≤ q.isolateMass J (A.peer V) := by
  have vs := (mem_filter.mp hv).1
  have a := A.picked vs
  have b := A.picked hu
  have ne : A.peer (A.peer V) ≠ V := A.opposite_tip vs (A.member _ hu)
  have cap : pairSum x (A.peer V) V ≤ 1 := by
    have low := pos.trans_le (A.tip_face hx vs)
    rw [face,pairSum_comm] at low
    by_contra! hi
    rw [min_eq_left hi.le] at low
    linarith only [low]
  let K := insert (A.peer (A.peer V)) (insert V (q.isolates J))
  have sub : K ⊆ q.final := by
    refine Subset.trans ?_ (q.blocks.sub _ (mem_filter.mp M.path.rel.1).1)
    exact insert_subset (mem_sdiff.mp (A.peer_away hu)).1
      (insert_subset (mem_inter.mp a.owner).1 ((filter_subset _ _).trans (q.terminal_sub J)))
  have eq : (∑ W ∈ K, q.bond q.F (A.peer V) W) = q.reception q.F (A.peer V) := by
    refine sum_subset sub fun W hw out => ?_
    apply ite_eq_right
    intro adj
    simp only [K,mem_insert,not_or] at out
    have h := (A.reverse hv).same_side (A.arrow hu)
      (mem_filter.mpr ⟨hw,q.indexed_le Subset.rfl adj⟩) out.2.1 out.1 out.2.2
    exact ne h.symm
  have nn := (mem_sdiff.mp (M.claimant_away (M.trace_sub vs))).2
  have away : A.peer (A.peer V) ∉ insert V (q.isolates J) := fun h =>
    (mem_insert.mp h).elim ne (mem_sdiff.mp (A.peer_away hu)).2
  have fin := q.ordinary_final (mem_inter.mp b.owner).2
  unfold K at eq
  rw [sum_insert away,sum_insert nn,(q.reception_full _).resolve_right (not_not.mpr fin)] at eq
  have pay := A.payment _ hu
  change M.traceDue (A.peer V) ≤ face x (A.peer V) (A.peer (A.peer V)) -
    surcharge x (A.peer (A.peer V)) - q.loss (A.peer V) at pay
  rw [face] at pay
  rcases le_total 1 (pairSum x (A.peer V) (A.peer (A.peer V))) with h|h
  · rw [min_eq_left h] at pay
    linarith only [pay,surcharge_nn (x:=x) (A.peer (A.peer V)),q.loss_nn hx fin,
      isolateMass_nn (q:=q) (J:=J) (U:=A.peer V) hx]
  rw [min_eq_right h] at pay
  unfold isolateMass
  linarith only [pay,eq,cap,q.bond_le hx q.F (A.peer V) V,
    q.bond_le hx q.F (A.peer V) (A.peer (A.peer V)),surcharge_nn (x:=x) (A.peer (A.peer V)),
    R.child_excess hx (q.final_sub fin)]

theorem adjacent_payment (hx : x ∈ subtourLP n) (hq : q.Full)
    (tight : A.unusedTurns < 0.00955) (hv : V ∈ A.reversals) (hu : A.peer V ∈ A.skipped) :
    0.00955 ≤ A.unusedTurns + 0.2*M.singleFees (A.peer V) := by
  have us := (mem_sdiff.mp hu).1
  have h := A.adjacent_mass hx hv us (A.weak_turn hx hq tight (mem_filter.mp hv).1)
  have hf := M.single_cap hx hq (mem_sdiff.mp us).1
  apply A.omitted_turn hx hq hu
  refine le_trans ?_ (add_le_add le_rfl (M.singleFees_le hx _))
  rw [add_min]
  apply le_min
  · rw [← MissBatch.betaFacts.2.2.2.2.2.2.1]
    exact mul_le_mul_of_nonneg_left hf tariff_values.2.1
  rw [traceRate]
  linarith only [MissBatch.betaFacts.2.2.2.2.2.1,MissBatch.betaFacts.2.2.2.2.2.2.1,
    mul_le_mul_of_nonneg_left h MissBatch.betaFacts.2.1,
    mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr MissBatch.betaFacts.2.2.2.1)]

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.adjacent_payment
