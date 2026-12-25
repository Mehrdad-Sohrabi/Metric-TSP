import Reservations.PathValenceCredit

/-!
# Counting the unused second allowances in a heavy basis
Of the ordinary children exactly as many as the cycle rank are leaves
in the prescribed forest. This estimate is independent of the number
of dense edges, so a short string gives useful additional credit.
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

def RetainedTest (t m p k z F N : ℕ) : Prop :=
  let a := t-p-2*k
  let r := contactMarks t m p k
  209*F + 428*r + 128*a + 158*k + 275*N ≤ 160*p + 1160*a + 1204*(k-1) + 63*m + 764*z

instance (t m p k z F N : ℕ) : Decidable (RetainedTest t m p k z F N) := by
  unfold RetainedTest
  infer_instance

theorem retained_numeric {t m p k z F N : ℕ} (hk : 1 ≤ k) (hp : p+2*k ≤ t)
    (h : RetainedTest t m p k z F N) :
    let a := (t:ℝ)-p-2*k
    let r := min (m:ℝ) (a+k-1+max 0 (2+(m:ℝ)-t))
    0.209*F + 0.428*r + 0.128*a + 0.158*k + 0.275*N ≤
      0.160*p + 1.160*a + 1.204*((k:ℝ)-1) + 0.063*m + 0.764*z := by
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
  have hv : 209*(F:ℝ)+428*(c:ℝ)+128*(a:ℝ)+158*(k:ℝ)+275*(N:ℝ) ≤
      160*(p:ℝ)+1160*(a:ℝ)+1204*↑(k-1:ℕ)+63*(m:ℝ)+764*(z:ℝ) :=
    by exact_mod_cast h
  rw [hc,ha,Nat.cast_sub hk,Nat.cast_one] at hv
  linarith only [hv]

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem valence_credit (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J) :
    0.489*(q.cycles J:ℝ) - 0.128*(q.spare (B.heavy J) J:ℝ) -
      0.158*((q.heavyClasses (B.heavy J) J).card:ℝ) ≤
      q.pressureCredit J + qE*q.hardLoss J + (q.hardLoss J - P.secondUse A J) +
        0.275*(((J ∩ q.ordinary).card:ℝ)-q.cycles J) := by
  have h₀ := (A.blocks J hj.1).dirs.retained_bill hx hj
    (P.order.priority hx hq J (mem_filter.mp hj.1).1)
  have h₁ := mul_le_mul_of_nonneg_left (q.exposure hx hq hj.1) dense_rates.1
  have h₂ := q.weight_le_credit J dense_rates.1 le_rfl
  rw [max_eq_left (sub_nonneg.mpr weight_limits.2.1)] at h₂
  rw [secondUse,dite_eq_left hj.1]
  linarith only [h₀,h₁,h₂,heavy_rate_pressure B hj]

def retainedProfile (J) :=
  RetainedTest (q.terminals J).card (q.marked J).card (q.isolates J).card
    (q.heavyClasses (B.heavy J) J).card (q.cycles J) (P.failures J) (J ∩ q.ordinary).card

theorem retained_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (h : P.retainedProfile J) :
    P.blockNet A G J ≤ q.pressureCredit J := by
  have hh := B.basis _ (mem_filter.mp hj.1).1
  have hk := q.classes_positive hj.2.1 (B.heavy J)
  have hp := q.classes_bound hj.1 hh (q.relevant_two hj)
  have he := retained_numeric (t:=(q.terminals J).card) (m:=(q.marked J).card)
    (p:=(q.isolates J).card) (z:=q.cycles J) (F:=P.failures J) (N:=(J ∩ q.ordinary).card)
    hk (by omega) h
  have hg : 0 ≤ P.groupsAt A J := by
    rw [groupsAt,dite_eq_left hj.1]
    exact Nat.cast_nonneg _
  have hv : 0 ≤ B.refund J + q.directBudget J + 0.0419*P.groupsAt A J := by
    linarith only [hg,q.direct_nonneg hx hq hj.1,B.refund_nn (mem_filter.mp hj.1).1]
  have hf := P.net_failures A G hx hq hs hsat hj
  have hr := linear_capped_marks (B:=B) hx hq hj
  have hc := P.valence_credit A hx hq hj
  unfold residualMarks endPenalty at hr
  unfold spare at hr hf hc
  push_cast at hr hf hc
  linarith only [he,hv,hf,hr,hc]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.retained_paid
