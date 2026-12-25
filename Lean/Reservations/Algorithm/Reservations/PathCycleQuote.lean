import Reservations.PathCyclePressure

/-! # A uniform price for the remaining terms at a block -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

def cyclePrice := ∑ J ∈ q.cyclic, (q.circuit J).pressure

namespace BlockTrees
variable {q} (B : BlockTrees q)

def room (J) :=
  if q.relevant J then 0.78 * (rankCost q J-B.remainingRank J) +
     (B.remainingRank J - B.completionLoss J) + q.deficiency J
  else 1.43927 * rankCost q J - (B.completionLoss J - q.deficiency J)

def totalRoom := ∑ J ∈ q.cyclic, B.room J

theorem completion_le_card (hx : x ∈ subtourLP n) (J) : B.completionLoss J ≤ B.remainingRank J := by
  rw [remainingRank,← mul_one ((B.tree J \ B.heavy J).card:ℝ),← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => sub_le_self _ (q.cap_nn hx _)

theorem remaining_le (hj : q.relevant J) : B.remainingRank J ≤ rankCost q J := by
  have h := (mem_filter.mp hj.1).1
  exact Nat.cast_le.mpr (q.completion_rank hj.1 hj.2.1 (B.basis _ h)
    (B.best _ h).toForest (B.best _ h).keeps)

theorem room_nn (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) : 0 ≤ B.room J := by
  rw [room]
  split
  next h =>
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (B.remaining_le h)))
      (sub_nonneg.mpr (B.completion_le_card hx J))) (le_max_right _ _)
  have hn : 0 ≤ rankCost q J := Nat.cast_nonneg _
  linarith only [B.remaining_bound hx hj,hn]

theorem totalRoom_nn (hx : x ∈ subtourLP n) : 0 ≤ B.totalRoom :=
  sum_nonneg fun _ hj => B.room_nn hx hj

theorem priced (J) :
    B.completionLoss J - q.deficiency J + 0.43927 * B.countFee J + B.room J ≤
      1.43927 * rankCost q J + 0.329 * (q.circuit J).pressure := by
  by_cases hj : q.relevant J
  · have h := (mem_filter.mp hj.1).1
    have g := (q.circuit J).cycle_payment hj (B.basis J h)
      (B.best _ h).toForest (B.best _ h).keeps
    change _ ≤ _ + 4*Incidence.paperPolicy.f*(rankCost q J - B.remainingRank J) at g
    rw [B.order_cost hj,room,ite_eq_left hj]
    norm_num [Incidence.paperPolicy,Column.f] at g
    linarith only [g,B.remaining_le hj,Nat.cast_nonneg (α := ℝ) (q.cycles J)]
  rw [countFee,ite_eq_right hj,room,ite_eq_right hj,(q.circuit J).no_hits hj]
  exact le_of_eq (by ring)

theorem contact_cyclic : B.contactCount = ∑ J ∈ q.cyclic, B.countFee J := by
  rw [contactCount,cyclic,sum_filter]
  exact sum_congr rfl fun J _ => by
    split
    · rfl
    next h =>
      have hn : ¬q.relevant J := fun g => h (mem_filter.mp g.1).2
      rw [countFee,ite_eq_right hn]

theorem cycle_quote :
    B.residualCost + 0.43927*B.contactCount + B.totalRoom ≤
      1.43927*q.terminalRank + 0.329*q.cyclePrice := by
  rw [residualCost,B.contact_cyclic,totalRoom,terminalRank,cyclePrice,
    mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun J _ => B.priced J

end BlockTrees

end Reservations.Bands.Region.Schedule
