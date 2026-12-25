import Reservations.PathDenseProfiles
import Reservations.PathNetProfiles

/-!
# A joint integer test for the active-block charge
The block may use a coarse test of its dimensions, or count the actual
failures and contacts on the selected tree. All terms refer to the
heavy prescriptions before optimizing the covering basis.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}

def contactMarks (t m p k : ℕ) := min m ((t-p-2*k)+(k-1)+(2+m-t))

def TrialTest (t m p k z F D : ℕ) : Prop :=
  let a := t-p-2*k
  let r := contactMarks t m p k
  let fee := 209*F+428*r
  let credit := 160*p+1160*a+1204*(k-1)+63*m
  fee ≤ credit ∨ fee+167*D+128*a+158*k ≤ credit+489*z

instance (t m p k z F D : ℕ) : Decidable (TrialTest t m p k z F D) := by
  unfold TrialTest
  infer_instance

theorem trial_numeric {t m p k z F D : ℕ} (hk : 1 ≤ k) (hp : p+2*k ≤ t)
    (h : TrialTest t m p k z F D) :
    let a := (t:ℝ)-p-2*k
    let r := min (m:ℝ) (a+k-1+max 0 (2+(m:ℝ)-t))
    let fee := 0.209*F+0.428*r
    let credit := 0.160*p+1.160*a+1.204*((k:ℝ)-1)+0.063*m
    fee ≤ credit ∨ fee+0.167*D+0.128*a+0.158*k ≤ credit+0.489*z := by
  let a := t-p-2*k
  let c := contactMarks t m p k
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
    change ((min m (a+(k-1)+(2+m-t)):ℕ):ℝ) = _
    rw [Nat.cast_min,Nat.cast_add,Nat.cast_add,he,ha,Nat.cast_sub hk,Nat.cast_one,← add_sub_assoc]
  dsimp only
  rcases h with h|h
  · have hv : 209*(F:ℝ)+428*(c:ℝ) ≤ 160*(p:ℝ)+1160*(a:ℝ)+1204*↑(k-1:ℕ)+63*(m:ℝ) :=
      by exact_mod_cast h
    rw [hc,ha,Nat.cast_sub hk,Nat.cast_one] at hv
    left
    linarith only [hv]
  have hv : 209*(F:ℝ)+428*(c:ℝ)+167*(D:ℝ)+128*(a:ℝ)+158*(k:ℝ) ≤
      160*(p:ℝ)+1160*(a:ℝ)+1204*↑(k-1:ℕ)+63*(m:ℝ)+489*(z:ℝ) :=
    by exact_mod_cast h
  rw [hc,ha,Nat.cast_sub hk,Nat.cast_one] at hv
  right
  linarith only [hv]

theorem linear_capped_marks (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J) :
    0.428*((q.marked J).card:ℝ) ≤ B.completionCap J + 0.428*residualMarks B J := by
  have hh := captured_direct (B:=B) hx hq hj
  have hn : 0 ≤ directCount B J := le_max_left _ _
  have ht : ((q.marked J).card:ℝ) - (q.spare (B.heavy J) J:ℝ) -
      (((q.heavyClasses (B.heavy J) J).card:ℝ)-1) - q.endPenalty J ≤ directCount B J :=
    le_max_right _ _
  unfold residualMarks
  rcases le_total ((q.marked J).card:ℝ)
      ((q.spare (B.heavy J) J:ℝ) + ((q.heavyClasses (B.heavy J) J).card:ℝ) - 1 +
        q.endPenalty J) with h|h
  · rw [min_eq_left h]
    linarith only [hh,hn]
  rw [min_eq_right h]
  linarith only [hh,ht]

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

def trialProfile (J : Finset (Piece n)) :=
  TrialTest (q.terminals J).card (q.marked J).card (q.isolates J).card
    (q.heavyClasses (B.heavy J) J).card (q.cycles J) (P.failures J) (P.dense J)

def contactProfile (J : Finset (Piece n)) :=
  netProfile B J ∨ denseProfile B J ∨ P.trialProfile J

instance (J) : Decidable (P.trialProfile J) := by
  unfold trialProfile
  infer_instance

instance (J) : Decidable (P.contactProfile J) := by
  unfold contactProfile
  infer_instance

theorem trial_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (h : P.trialProfile J) :
    P.blockNet A G J ≤ q.pressureCredit J := by
  have hh := B.basis _ (mem_filter.mp hj.1).1
  have hk := q.classes_positive hj.2.1 (B.heavy J)
  have hp := q.classes_bound hj.1 hh (q.relevant_two hj)
  have he := trial_numeric (t:=(q.terminals J).card) (m:=(q.marked J).card)
    (p:=(q.isolates J).card) (z:=q.cycles J) (F:=P.failures J) (D:=P.dense J)
    hk (by omega) h
  have hg : 0 ≤ P.groupsAt A J := by
    rw [groupsAt,dite_eq_left hj.1]
    exact Nat.cast_nonneg _
  have hv : 0 ≤ B.refund J + q.directBudget J + 0.0419*P.groupsAt A J := by
    linarith only [hg,q.direct_nonneg hx hq hj.1,B.refund_nn (mem_filter.mp hj.1).1]
  have hf := P.net_failures A G hx hq hs hsat hj
  have hr := linear_capped_marks (B:=B) hx hq hj
  have hc := P.high_credit A hx hq hsat hj
  unfold residualMarks endPenalty at hr
  unfold spare at hr hf hc
  push_cast at hr hf hc
  rcases he with he|he
  · linarith only [he,hv,hf,hr,q.pressureCredit_nn J,
      mul_nonneg qe_nonneg (q.hard_nn hx J),P.second_le A hx hj]
  linarith only [he,hv,hf,hr,hc]

theorem contact_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (h : P.contactProfile J) :
    P.blockNet A G J ≤ q.pressureCredit J := by
  rcases h with h|h|h
  · exact (P.net_paid A G hx hq hj h).trans (q.pressureCredit_nn _)
  · exact P.dense_paid A G hx hq hs hsat hj h
  exact P.trial_paid A G hx hq hs hsat hj h

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.contact_paid
