import Reservations.PathMarkContacts

/-!
# Pricing the losses before restricting the cycle rank
At the rate 0.0436 the existing hard-loss allowance covers the
three worst-case incidences. This yields a positive linear credit
at low cycle ranks as well as the high-rate test.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}

theorem low_rates : 0.0436 ≤ (Paths.Price.w₀:ℝ) ∧ 3*0.0436 ≤ qE ∧
    0.0436*(2*(Column.f:ℝ)) ≤ 0.0145 := by
  norm_num [Paths.Price.w₀,Column.k,Column.f,Column.ded,qE,Paths.Price.qE,Paths.Price.τ,
    Column.cQ,Column.zeta,Column.mu,Column.rho,Column.v,Column.B,Column.h,Column.fH,
    Column.theta,Column.R]

theorem low_credit (B : q.BlockTrees) (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : q.relevant J) :
    0.0727*(q.cycles J:ℝ) - 0.0145*((q.spare (B.heavy J) J:ℝ) +
      (q.heavyClasses (B.heavy J) J).card) ≤ q.pressureCredit J + qE*q.hardLoss J := by
  have hb := (mem_filter.mp hj.1).1
  have hh := B.basis J hb
  have he := B.best J hb
  have h₁ : (((B.tree J \ B.heavy J).card:ℝ) + (q.strings J).card) + 1 =
      (q.terminals J).card + (q.cycles J:ℝ) := by
    exact_mod_cast q.rank_excess hj hh he.toForest he.keeps
  have h₂ : (((B.tree J \ B.heavy J).card:ℝ) + 1) =
      (q.heavyClasses (B.heavy J) J).card + ((q.isolates J).card:ℝ) := by
    exact_mod_cast q.completion_count hj.1 hh he.toForest he.keeps
  obtain ⟨hw,hq',hs⟩ := low_rates
  have ht := q.weight_le_credit J (by norm_num : 0 ≤ (0.0436:ℝ)) (hw.trans weight_limits.2.1)
  rw [max_eq_right (sub_nonpos.mpr hw),zero_mul,sub_zero] at ht
  unfold spare
  push_cast
  linarith only [h₁,h₂,ht,q.exposure hx hq hj.1,(q.circuit J).pressure_strings hj,
    mul_le_mul_of_nonneg_right hq' (q.hard_nn hx J),
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) (q.strings J).card)]

def LowTest (t m p k z F : ℕ) : Prop :=
  let a := t-p-2*k
  let r := contactMarks t m p k
  2090*F + 4280*r + 145*(a+k) ≤ 1600*p + 11600*a + 12040*(k-1) + 630*m + 727*z

instance (t m p k z F : ℕ) : Decidable (LowTest t m p k z F) := by
  unfold LowTest
  infer_instance

theorem low_numeric {t m p k z F : ℕ} (hk : 1 ≤ k) (hp : p+2*k ≤ t)
    (h : LowTest t m p k z F) :
    let a := (t:ℝ)-p-2*k
    let r := min (m:ℝ) (a+k-1+max 0 (2+(m:ℝ)-t))
    0.209*F + 0.428*r + 0.0145*(a+k) ≤
      0.160*p + 1.160*a + 1.204*((k:ℝ)-1) + 0.063*m + 0.0727*z := by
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
  have hv : 2090*(F:ℝ)+4280*(c:ℝ)+145*((a:ℝ)+k) ≤
      1600*(p:ℝ)+11600*(a:ℝ)+12040*↑(k-1:ℕ)+630*(m:ℝ)+727*(z:ℝ) :=
    by exact_mod_cast h
  rw [hc,ha,Nat.cast_sub hk,Nat.cast_one] at hv
  linarith only [hv]

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

def lowProfile (J) :=
  LowTest (q.terminals J).card (q.marked J).card (q.isolates J).card
    (q.heavyClasses (B.heavy J) J).card (q.cycles J) (P.failures J)

theorem low_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (h : P.lowProfile J) :
    P.blockNet A G J ≤ q.pressureCredit J := by
  have hh := B.basis _ (mem_filter.mp hj.1).1
  have hk := q.classes_positive hj.2.1 (B.heavy J)
  have hp := q.classes_bound hj.1 hh (q.relevant_two hj)
  have he := low_numeric (t:=(q.terminals J).card) (m:=(q.marked J).card)
    (p:=(q.isolates J).card) (z:=q.cycles J) (F:=P.failures J)
    hk (by omega) h
  have hg : 0 ≤ P.groupsAt A J := by
    rw [groupsAt,dite_eq_left hj.1]
    exact Nat.cast_nonneg _
  have hv : 0 ≤ B.refund J + q.directBudget J + 0.0419*P.groupsAt A J := by
    linarith only [hg,q.direct_nonneg hx hq hj.1,B.refund_nn (mem_filter.mp hj.1).1]
  have hf := P.net_failures A G hx hq hs hsat hj
  have hr := linear_capped_marks (B:=B) hx hq hj
  have hc := low_credit B hx hq hj
  unfold residualMarks endPenalty at hr
  unfold spare at hr hf hc
  push_cast at hr hf hc
  linarith only [he,hv,hf,hr,hc,P.second_le A hx hj]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.low_paid
