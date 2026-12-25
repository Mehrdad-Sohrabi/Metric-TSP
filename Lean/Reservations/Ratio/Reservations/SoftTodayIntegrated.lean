import Reservations.SoftTodayHeight
import Reservations.SoftTodayJoint

/-!
# Two height comparisons using the actual circuit counts

At a positive shortfall either the integrated two-exit fee is limiting,
or the limiting height has a spanning forest of direct edges. Keep the
same branch for both rates in the circuit calculation.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5100000
set_option maxRecDepth 9100

def HeightTest (t m p k z F L Q : ℕ) :=
  let a := t-p-2*k
  let u := k-1
  (160*p+871*a+1204*u+489*z < 209*F+76*m+334*Q+158*L ∧
    160*p+871*a+1204*u+218*z < 209*F+76*m+96*Q+44*L) ∨
  (739*p+1160*a+1783*u+489*z < 209*F+365*m+334*Q+158*L ∧
    739*p+1160*a+1783*u+218*z < 209*F+365*m+96*Q+44*L)

theorem height_test {t m p k z F L Q : ℕ} {cost : ℝ} (hk : 1 ≤ k) (ht : p+2*k ≤ t)
    (hf : cost ≤ (Column.ell:ℝ)*twoExitFee t m p k)
    (high : 0.160*(p:ℝ)+1.160*((t:ℝ)-p-2*k)+1.204*((k:ℝ)-1)+0.489*(z:ℝ) <
      0.209*(F:ℝ)+cost+0.334*(Q:ℝ)+0.158*(L:ℝ))
    (mid : 0.160*(p:ℝ)+1.160*((t:ℝ)-p-2*k)+1.204*((k:ℝ)-1)+0.218*(z:ℝ) <
      0.209*(F:ℝ)+cost+0.096*(Q:ℝ)+0.044*(L:ℝ)) :
    HeightTest t m p k z F L Q := by
  let a := t-p-2*k
  let u := k-1
  have ha : (a:ℝ) = t-(p:ℝ)-2*k := by
    unfold a
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hu : (u:ℝ) = (k:ℝ)-1 := by
    unfold u
    rw [Nat.cast_sub hk,Nat.cast_one]
  rw [← ha,← hu] at high mid
  rw [twoExitFee,← ha,add_sub_assoc,← hu,mul_max_of_nonneg _ _
    (by norm_num [Column.ell] : 0 ≤ (Column.ell:ℝ))] at hf
  have h₁ := Nat.cast_nonneg (α:=ℝ) a
  have h₂ := Nat.cast_nonneg (α:=ℝ) m
  have h₃ := Nat.cast_nonneg (α:=ℝ) p
  have h₄ := Nat.cast_nonneg (α:=ℝ) u
  rcases le_max_iff.mp hf with h|h
  · have hc : cost ≤ 0.289*(a:ℝ)+0.076*(m:ℝ) := by
      norm_num [Column.ell] at h
      linarith only [h,h₁,h₂]
    left
    have ph : 160*(p:ℝ)+871*a+1204*u+489*z < 209*(F:ℝ)+76*m+334*Q+158*L := by
      linarith only [hc,high]
    have pm : 160*(p:ℝ)+871*a+1204*u+218*z < 209*(F:ℝ)+76*m+96*Q+44*L := by
      linarith only [hc,mid]
    exact ⟨by exact_mod_cast ph,by exact_mod_cast pm⟩
  have hc : cost ≤ 0.365*(m:ℝ)-0.579*((p:ℝ)+u) := by
    norm_num [Column.ell] at h
    linarith only [h,h₂,h₃,h₄]
  right
  have ph : 739*(p:ℝ)+1160*a+1783*u+489*z < 209*(F:ℝ)+365*m+334*Q+158*L := by
    linarith only [hc,high]
  have pm : 739*(p:ℝ)+1160*a+1783*u+218*z < 209*(F:ℝ)+365*m+96*Q+44*L := by
    linarith only [hc,mid]
  exact ⟨by exact_mod_cast ph,by exact_mod_cast pm⟩

namespace PriceRun
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem height_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated)
    (hj : q.relevant J) (ht : 3 ≤ (q.terminals J).card) (h : 0 < P.localGap A G J) :
    HeightTest (q.terminals J).card (q.marked J).card (q.isolates J).card
      (q.heavyClasses (B.heavy J) J).card (q.cycles J) (P.failures J)
      (liveCount B J) (chargedCount B J) := by
  have hb := (mem_filter.mp hj.1).1
  have hn := P.xp_nn A G hx hq hf hb
  have he := q.bridgeCreditAt_nn hx hj.1
  rw [localGap,ite_eq_left hj.2] at h
  have hk := q.classes_positive hj.2.1 (B.heavy J)
  have hc := q.classes_bound hj.1 (B.basis _ hb) (q.relevant_two hj)
  have hd := height_integral hx hq hj (B.basis _ hb) (B.best _ hb)
  have fee : q.allMarks J - B.completionCap J - q.directBudget J ≤
      (Column.ell:ℝ)*twoExitFee (q.terminals J).card (q.marked J).card
        (q.isolates J).card (q.heavyClasses (B.heavy J) J).card := by
    unfold BlockTrees.completionCap
    linarith only [hd]
  have ha : (q.spare (B.heavy J) J:ℝ) =
      (q.terminals J).card - ((q.isolates J).card:ℝ)-2*(q.heavyClasses (B.heavy J) J).card := by
    unfold spare
    push_cast
    rfl
  refine height_test hk (by omega) fee ?_ ?_
  · have hh := P.live_funding A G hx hq hs hsat hj ht HeavyDirections.heavyRate le_rfl
    rw [liveCredit,max_eq_left (sub_nonneg.mpr weight_limits.2.1),ha] at hh
    linarith only [h,hn,he,hh,P.live_rate hx hq hj]
  have rates : qE ≤ (Paths.Price.w₀:ℝ) ∧ 0.262 ≤ 2*qE ∧
      qE*(2*(Column.f:ℝ)) ≤ 0.044 := by
    norm_num [Paths.Price.w₀,Column.k,Column.f,Column.ded,qE,Paths.Price.qE,Paths.Price.τ,
      Column.cQ,Column.zeta,Column.mu,Column.rho,Column.v,Column.B,Column.h,Column.fH,
      Column.theta,Column.R]
  have hh := P.live_funding A G hx hq hs hsat hj ht HeavyDirections.middleRate
    (rates.1.trans weight_limits.2.1)
  rw [liveCredit,max_eq_right (sub_nonpos.mpr rates.1),zero_mul,sub_zero,ha] at hh
  have ho := P.order.priority hx hq J hb
  have hp := mul_le_mul_of_nonneg_left ((q.circuit J).live_pressure hj ho)
    HeavyDirections.middleRate.weight_nn
  unfold liveCount at *
  linarith only [h,hn,he,hh,hp,
    mul_le_mul_of_nonneg_right rates.2.1 (Nat.cast_nonneg (α:=ℝ) (q.cycles J)),
    mul_le_mul_of_nonneg_right rates.2.2
      (add_nonneg (Nat.cast_nonneg (α:=ℝ) ((q.circuit J).liveStrings (B.heavy J)).card)
        (Nat.cast_nonneg (α:=ℝ) (q.cycles J)))]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.height_of_pos
