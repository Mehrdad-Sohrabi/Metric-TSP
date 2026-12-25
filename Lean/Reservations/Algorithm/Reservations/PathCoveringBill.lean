import Reservations.PathOptimizedBases
import Reservations.PathAnyAttachments
import Reservations.PathSkippedExact

/-!
# Section 6.4, covering-tree inequality (path:tree)

Separate the heavy prescriptions from the actual Y - C_max and r_I - C_I
terms. This bound applies to every extension by attachment edges. The
reduction below leaves only the prescription and exchange estimate on
the heavy edges, before conducting the common calculation.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Bands
set_option maxHeartbeats 2700000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d} {hx : x ∈ subtourLP n}

namespace Bands.Region.Schedule.BlockTrees
variable {q : Schedule R R.children} {J : Finset (Piece n)} (B : BlockTrees q)

/-- Y - C_max in an active block, and r_I - C_I otherwise. -/
def netCompletion (J : Finset (Piece n)) :=
  if q.active J then B.remainingRank J - B.completionCap J
  else rankCost q J - (if (q.marked J).Nonempty then B.capTotal J - 1 else 0)

def completionBill := ∑ J ∈ q.cyclic, B.netCompletion J

def skipCount :=
  ∑ J ∈ q.cyclic, if 2 ≤ (q.terminals J).card then
    ((q.skippedStrings (B.heavy J) J).card:ℝ) else 0

theorem skip_rank : B.skipCount =
    ∑ J ∈ q.cyclic, if 2 ≤ (q.terminals J).card then
      ((q.heavyPool J).card:ℝ) - q.final.card + numComp (q.heavyPool J) else 0 := by
  refine sum_congr rfl fun J hj => ?_
  rw [q.skipped_eq_rank hj (B.basis _ (mem_filter.mp hj).1)]

theorem active_net (hj : J ∈ q.cyclic) (ha : q.active J) :
    B.netCompletion J =
      (((q.heavyClasses (B.heavy J) J).card:ℝ) + (q.isolates J).card - 1) -
        B.completionCap J := by
  have h := (mem_filter.mp hj).1
  have hh := congrArg (Nat.cast : ℕ → ℝ)
    (q.completion_count hj (B.basis _ h) (B.best _ h).toForest (B.best _ h).keeps)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one] at hh
  rw [netCompletion,ite_eq_left ha,remainingRank]
  linarith only [hh]

theorem completion_point (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) :
    B.completionLoss J - q.deficiency J ≤ B.netCompletion J := by
  have hn : 0 ≤ q.deficiency J := le_max_right _ _
  rw [netCompletion]
  split
  · rw [← B.completion_exact]
    exact sub_le_self _ hn
  next ha =>
    split
    · have h := (mem_filter.mp hj).1
      have hs : 2 ≤ J.card := q.blocks.size_two h
      have he : B.loss J = B.completionLoss J := by
        rw [completionLoss,B.inactive_empty h ha,sdiff_empty,loss]
      rw [← he,B.loss_card h,rankCost,q.inactive_terminals ha,Nat.cast_sub hs,Nat.cast_ofNat]
      linarith only [hn]
    rw [sub_zero]
    exact B.remaining_bound hx hj

theorem completion_paid (hx : x ∈ subtourLP n) :
    q.attachmentCount + (∑ e ∈ B.all, (1-q.cap e)) ≤
      2*q.steps.card + q.D/2 + (∑ e ∈ B.fixed, (1-q.cap e)) + B.completionBill := by
  exact (B.bill_left hx).trans (add_le_add le_rfl
    (sum_le_sum fun _ hj => B.completion_point hx hj))

theorem net_same (A : BlockTrees q) (hj : J ∈ q.cyclic) :
    B.netCompletion J = A.netCompletion J := by
  have h := (mem_filter.mp hj).1
  have hh := B.completion_cap_same A h
  rw [netCompletion,netCompletion,B.completion_rank_same A h,hh]
  by_cases ha : q.active J
  · rw [ite_eq_left ha,ite_eq_left ha]
  rw [completionCap,completionCap,B.inactive_empty h ha,A.inactive_empty h ha,
    sdiff_empty,sdiff_empty] at hh
  rw [show B.capTotal J = A.capTotal J from hh]

end Bands.Region.Schedule.BlockTrees

namespace Grid.Blocks
variable {L : d.Schedules hx} {K : Labels n} (B : Blocks L)

def netTotal := ∑ R, R.price * (B R).completionBill
def totalSkipped := ∑ R, R.price * (B R).skipCount
def rankCharge := B.netTotal + 2*(Column.f:ℝ)*B.totalSkipped

theorem net_invariant (A : Blocks L) : B.netTotal = A.netTotal :=
  sum_congr rfl fun R _ => congrArg (R.price * ·)
    (sum_congr rfl fun _ hj => (B R).net_same (A R) hj)

theorem covering_bound (C : ChildTrees d) (sub : ∀ R, (B R).lift ⊆ C.tree R)
    (hc : IsMetric c) (ht : IsKruskal (-c) K) (M : Finset (Fin (C.fullPrescription K).count)) :
    (((C.fullPrescription K).withMid M).links L hc ht).path ≤
      2*Nsites L + L.missing/2 + L.fixedLoss B + B.netTotal := by
  refine (B.any_path C sub hc ht M).trans ?_
  rw [site_reindex,Schedules.missing,Schedules.fixedLoss,netTotal,mul_sum,sum_div,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  refine (mul_le_mul_of_nonneg_left ((B R).completion_paid hx) (d.positive R.level).le).trans_eq ?_
  unfold Region.price Schedules.specified
  ring

/-- Section 6.4, with B the pre-exchange path bases and A the covering
bases. All nonprescription terms are discharged on the actual child trees. -/
theorem path_tree (A : Blocks L) (C : ChildTrees d) (sub : ∀ R, (A R).lift ⊆ C.tree R)
    (hc : IsMetric c) (ht : IsKruskal (-c) K) (M : Finset (Fin (C.fullPrescription K).count))
    (w u plus xf : ℝ)
    (prescribed : L.fixedLoss B ≤ w + (L.QO + L.QC) + u + L.HO - plus +
      2*(Column.f:ℝ)*B.totalSkipped)
    (exchange : L.fixedLoss A + xf ≤ L.fixedLoss B) :
    (((C.fullPrescription K).withMid M).links L hc ht).path ≤
      2*Nsites L + L.missing/2 + w + (L.QO + L.QC) + u + L.HO - plus +
        B.rankCharge - xf := by
  rw [rankCharge]
  linarith only [A.covering_bound C sub hc ht M,prescribed,exchange,B.net_invariant A]

end Grid.Blocks
end Reservations
