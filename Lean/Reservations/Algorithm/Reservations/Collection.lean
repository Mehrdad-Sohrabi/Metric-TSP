import Reservations.Accounting
import Reservations.Interpolation

/-!
# From the pre-maximum inequality to the common price bound
Section 14. All quantities have their original units except that 'w.internal'
and 'w.root' stand for 2 H_int and 2 S₀. No shift is optimized separately.
-/
noncomputable section
namespace Reservations
open Column
namespace Collection
set_option maxHeartbeats 1800000

def invV : Rat := 1/v
def gapMultiplier : Rat := 1/v + b/t
def premiumRate : Rat := (1/h-1)*rho/(2*v)
def miss : Rat := d+(1+R)/2+share+max cQ 2.6+gamma
def rootCharge : Rat := k+sig+2*(cQ+gamma)
def skipped : Rat := Ggap-A-3.74*ds/2
def extMultiplier : Rat := delta/(42*(2-theta))
def gross : Rat := miss+extCost*extMultiplier

theorem signs : 0 ≤ gapMultiplier ∧ 0 ≤ d ∧ 0 ≤ extCost ∧ 0 ≤ gross := by decide +kernel

theorem relations :
    base = invV + P ∧
    omega = gapMultiplier*(1-chi)/2 ∧
    Prem = Br-omega ∧
    Pint = premiumRate + gross*chi - d*chi ∧
    Proot = rootCharge+d-d*chi ∧
    Pgap = skipped-omega-d := by decide +kernel

def We (w : Weights) := w.e0+w.e1+w.e2+w.e3
def allExcess (w : Weights) := We w+w.removed

/-- Local prices for remaining children. The "charge" is the expense after
deducting the truncated credit and the formation-price refund. A boundary
child may use either incident majorant, including both one-sided limits. -/
structure Children (w : Weights) (amount : ℝ) where
  count : ℕ
  excess : Fin count → ℝ
  price : Fin count → ℝ
  charge : Fin count → ℝ
  price_nn : ∀ i, 0 ≤ price i
  major : ∀ i, Envelope.Majorized (excess i) (charge i)
  total : ∑ i, price i * excess i = We w
  accounting : amount ≤ (∑ i, price i * charge i) + (omega:ℝ)*We w

theorem Children.cap {w : Weights} {amount : ℝ} (a : Children w amount) :
    amount ≤ (peak:ℝ)*w.e0+(peak:ℝ)*w.e1+(peak:ℝ)*w.e2+(peak:ℝ)*w.e3+(omega:ℝ)*We w := by
  have h : (∑ i, a.price i * a.charge i) ≤ (peak:ℝ)*We w := by
    rw [← a.total,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (a.major i).le (a.price_nn i)
  refine a.accounting.trans ?_
  unfold We at *
  linarith

/-- Keep the contribution of the four remaining-child ranges together.
'children' contains the deductions A_τ min(e,τ) before subtracting ω₀. -/
structure Raw (w : Weights) (ε H D residual F : ℝ) where
  M : ℝ
  Zgap : ℝ
  regions : ℝ
  qExt : ℝ
  children : ℝ
  cut : M ≤ (chi:ℝ)*w.internal
  refund : regions ≤ (chi:ℝ)*allExcess w - (1-(chi:ℝ))*w.gap + w.root
  formation : (1-(chi:ℝ))*(allExcess w+w.gap)/2 ≤ Zgap
  exterior : qExt ≤ ε + precision + (extMultiplier:ℝ)*M
  ranges : Children w children
  collected : F ≤ (invV:ℝ)*ε + (premiumRate:ℝ)*w.internal - (gapMultiplier:ℝ)*Zgap +
    (d:ℝ)*regions + (miss:ℝ)*M + (rootCharge:ℝ)*w.root + (extCost:ℝ)*qExt +
    (poleCost:ℝ)*(ε+precision) + (P:ℝ)*(ε+D-(u:ℝ)*H)-residual +
    (Br:ℝ)*w.removed + (skipped:ℝ)*w.gap + children

theorem Raw.bound {w : Weights} {ε H D residual F : ℝ}
    (a : Raw w ε H D residual F) :
    F ≤ (base:ℝ)*ε + ((extCost:ℝ)+poleCost)*(ε+precision) + (d:ℝ)*chi*w.sum +
      w.prices peak peak peak peak + (P:ℝ)*(D-(u:ℝ)*H) - residual := by
  obtain ⟨b0,b1,b2,b3,b4,b5⟩ := relations
  have nn0 : 0 ≤ (gapMultiplier:ℝ) := by exact_mod_cast signs.1
  have nn1 : 0 ≤ (d:ℝ) := by exact_mod_cast signs.2.1
  have nn2 : 0 ≤ (extCost:ℝ) := by exact_mod_cast signs.2.2.1
  have nn3 : 0 ≤ (gross:ℝ) := by exact_mod_cast signs.2.2.2
  have h0 := mul_le_mul_of_nonneg_left a.formation nn0
  have h1 := mul_le_mul_of_nonneg_left a.refund nn1
  have h2 := mul_le_mul_of_nonneg_left a.exterior nn2
  have h3 := mul_le_mul_of_nonneg_left a.cut nn3
  have h4 := a.ranges.cap
  unfold Weights.prices Weights.sum
  rw [b0,b2,b3,b4,b5,b1]
  rw [b1] at h4
  unfold gross at h3 ⊢
  unfold allExcess We at h0 h1
  unfold We at h4
  push_cast at h3 h4 ⊢
  linear_combination a.collected + h0 + h1 + h2 + h3 + h4

end Collection
end Reservations
