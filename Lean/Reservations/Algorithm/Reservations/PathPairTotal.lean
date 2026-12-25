import Reservations.PathPairOpening

/-!
# Section 6.3, exact global payments of removed pairs

The credit on mate labels uses the same realized tree as the other
comparisons, even when this path reservation tracks a different mate.
The pair kits are evaluated against the specified earlier edges.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Route Schedules
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} (W : Realized L T)

theorem mate_value (i : Fin L.m) : mateCredit (L.site i) (L.step i) =
    L.price i * W.fixedLabel i := by
  obtain ⟨hs,hk,hm⟩ := W.mate i
  have hv : mateCost (L.step i) c = c (W.plan.a i) := Bands.least_eq ((L.kind_zero hs).mp hk) hm
  have hp : 0 < L.price i := d.positive _
  rw [mateCredit,hv,Realized.fixedLabel,Realized.rawPrice,mul_left_comm,
    mul_sub (L.price i),mul_div_cancel₀ _ hp.ne',mul_one]
  rfl

theorem pair_payments :
    payments W = ∑ R, ∑ s ∈ (L.localPlan R).steps, pairPayment R s := by
  rw [← L.by_region pairPayment,Paths.Global.payments,atSites]
  refine sum_congr rfl fun i _ => ?_
  rw [pairPayment,mate_value W]
  change L.price i * ((L.trial i).z + W.fixedLabel i + (Column.B:ℝ)*tracked L i) =
    L.price i * (L.trial i).z + L.price i * W.fixedLabel i +
    tracked L i*((Column.B:ℝ)*L.price i)
  ring

theorem pair_total :
    (∑ R, ∑ s ∈ (L.localPlan R).steps, L.stepAllowance R s) =
      (Column.mu:ℝ)*attachments L + pairAllowance L - (Column.rho:ℝ)*Nsites L - payments W := by
  rw [pair_payments,attachments,pairAllowance,site_reindex,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun R _ => ?_
  simp only [stepAllowance,mainAllowance,sum_add_distrib,sum_sub_distrib,
    sum_const,nsmul_eq_mul,← mul_sum,attachmentCount,Grid.mu_eq]
  ring

structure PairRun (L : d.Schedules hx) (H : d.Region → Edges n) where
  kit : d.Region → Kit n
  tracked : d.Region → Edges n
  mark : ∀ R, MarkedOpening (L.localPlan R) (H R) (kit R) (tracked R)

namespace PairRun
variable {H : d.Region → Edges n} (A : PairRun L H)

def paid := ∑ R, (Charge c c x (A.kit R) + cost (L.pairFee R) (A.tracked R))
def count := ∑ R, R.price*((A.tracked R).card:ℝ)
def earlier (R) := H R + (A.kit R).1

theorem count_le : A.count ≤ Nsites L := by
  rw [count,site_reindex]
  exact sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (A.mark R).count)
    (d.positive R.level).le

theorem construct (hc : IsMetric c) (H : d.Region → Edges n) :
    ∃ A : PairRun L H, A.paid - (Column.B:ℝ)*A.count ≤
      (Column.mu:ℝ)*attachments L + pairAllowance L - (Column.rho:ℝ)*Nsites L - payments W := by
  choose K D hm ha using fun R => L.opening_price hc (L.localPlan R) (H R)
  refine ⟨⟨K,D,hm⟩,?_⟩
  rw [← pair_total W,paid,count,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun R _ => ?_
  dsimp only
  rw [add_sub_assoc,← mul_assoc]
  exact ha R

end PairRun
end Reservations.Grid.PriceFamily
#print axioms Reservations.Grid.PriceFamily.PairRun.construct
