import Reservations.PathDenseNet

/-!
# Integer tests for blocks of arbitrary cycle rank
The two prices have opposite slopes as functions of the cycle rank.
Combining them eliminates this variable, leaving structural families
that are payable independently of the number and lengths of the strings.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 3000000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}

def DenseTest (t m p k z : ℕ) : Prop :=
  let a := t-p-2*k
  let c := min m (a+(k-1)+(2+m-t))
  209*z+365*c+258*p+50*(k-1)+418 ≤ 742*a ∨
    365*c+592*p+1210*(k-1)+910 ≤ 113*z+280*a

instance (t m p k z : ℕ) : Decidable (DenseTest t m p k z) := by
  unfold DenseTest
  infer_instance

theorem dense_uniform {t m p k z : ℕ}
    (h : 117530 * min m ((t-p-2*k)+(k-1)+(2+m-t)) + 152882*p +
      258540*(k-1) + 237424 ≤ 142366*(t-p-2*k)) : DenseTest t m p k z := by
  unfold DenseTest
  omega

theorem dense_numeric {t m p k z : ℕ} (hk : 1 ≤ k) (hp : p+2*k ≤ t)
    (h : DenseTest t m p k z) :
    let a := (t:ℝ)-p-2*k
    let c := min (m:ℝ) (a+k-1+max 0 (2+(m:ℝ)-t))
    0.209*z + 0.365*c + 0.258*p - 0.742*a + 0.050*((k:ℝ)-1) + 0.418 ≤ 0 ∨
      -0.113*z + 0.365*c + 0.592*p - 0.280*a + 1.210*((k:ℝ)-1) + 0.910 ≤ 0 := by
  let a := t-p-2*k
  let c := min m (a+(k-1)+(2+m-t))
  have ha : (a:ℝ) = t-(p:ℝ)-2*k := by
    unfold a
    rw [Nat.cast_sub (show 2*k ≤ t-p by omega),Nat.cast_sub (show p ≤ t by omega)]
    push_cast
    rfl
  have he : (↑(2+m-t:ℕ):ℝ) = max 0 (2+(m:ℝ)-t) := by
    rcases le_total t (2+m) with h|h
    · rw [Nat.cast_sub h,max_eq_right]
      · push_cast;ring
      · exact sub_nonneg.mpr (by exact_mod_cast h)
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left]
      exact sub_nonpos.mpr (by exact_mod_cast h)
  have hc : (c:ℝ) = min (m:ℝ) ((t:ℝ)-p-2*k+k-1+max 0 (2+(m:ℝ)-t)) := by
    unfold c
    rw [Nat.cast_min,Nat.cast_add,Nat.cast_add,he,ha,Nat.cast_sub hk,Nat.cast_one,← add_sub_assoc]
  dsimp only
  rcases h with h|h
  · have hv : 209*(z:ℝ)+365*(c:ℝ)+258*(p:ℝ)+50*↑(k-1:ℕ)+418 ≤ 742*(a:ℝ) :=
      by exact_mod_cast h
    rw [hc,ha,Nat.cast_sub hk,Nat.cast_one] at hv
    left
    linarith only [hv]
  have hv : 365*(c:ℝ)+592*(p:ℝ)+1210*↑(k-1:ℕ)+910 ≤ 113*(z:ℝ)+280*(a:ℝ) :=
    by exact_mod_cast h
  rw [hc,ha,Nat.cast_sub hk,Nat.cast_one] at hv
  right
  linarith only [hv]

def denseProfile (B : q.BlockTrees) (J) :=
  DenseTest (q.terminals J).card (q.marked J).card (q.isolates J).card
    (q.heavyClasses (B.heavy J) J).card (q.cycles J)

instance (B : q.BlockTrees) (J) : Decidable (denseProfile B J) := by
  unfold denseProfile
  infer_instance

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem dense_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (h : denseProfile B J) :
    P.blockNet A G J ≤ q.pressureCredit J := by
  have hh := B.basis _ (mem_filter.mp hj.1).1
  have hk := q.classes_positive hj.2.1 (B.heavy J)
  have hp := q.classes_bound hj.1 hh (q.relevant_two hj)
  have he := dense_numeric (t:=(q.terminals J).card) (m:=(q.marked J).card)
    (p:=(q.isolates J).card) (z:=q.cycles J) hk (by omega) h
  have hg : 0 ≤ P.groupsAt A J := by
    rw [groupsAt,dite_eq_left hj.1]
    exact Nat.cast_nonneg _
  have hd : 0 ≤ directCount B J := le_max_left _ _
  have hv : 0 ≤ B.refund J + q.directBudget J + 0.0419*P.groupsAt A J +
      0.063*directCount B J := by
    linarith only [hg,hd,q.direct_nonneg hx hq hj.1,B.refund_nn (mem_filter.mp hj.1).1]
  rcases he with he|he
  · have h₀ := P.dense_net A G hx hq hs hsat hj
    unfold residualMarks endPenalty spare at h₀
    push_cast at h₀
    linarith only [h₀,hv,he,q.pressureCredit_nn J]
  have h₀ := P.dense_funded A G hx hq hs hsat hj
  unfold residualMarks endPenalty spare at h₀
  push_cast at h₀
  linarith only [h₀,hv,he]

theorem connected_any_cycles (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (hp : (q.isolates J).card = 0)
    (hk : (q.heavyClasses (B.heavy J) J).card = 1)
    (ht : 22 ≤ (q.terminals J).card ∨
       7 ≤ (q.terminals J).card ∧ 2*(q.marked J).card ≤ (q.terminals J).card ∨
       4 ≤ (q.terminals J).card ∧ (q.marked J).card = 0) :
    P.blockNet A G J ≤ q.pressureCredit J := by
  have hm := card_le_card (q.mark_terminal_base J)
  apply P.dense_paid A G hx hq hs hsat hj
  unfold denseProfile
  apply dense_uniform
  omega

theorem large_any_cycles (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J)
    (ht : 22 + 8*(q.isolates J).card + 18*((q.heavyClasses (B.heavy J) J).card-1)
      ≤ (q.terminals J).card) :
    P.blockNet A G J ≤ q.pressureCredit J := by
  have hm := card_le_card (q.mark_terminal_base J)
  have hk := q.classes_positive hj.2.1 (B.heavy J)
  apply P.dense_paid A G hx hq hs hsat hj
  unfold denseProfile
  apply dense_uniform
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.large_any_cycles
