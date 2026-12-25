import Reservations.Rates
import Reservations.Density
import RecursiveTSP.Ratio

/-!
# Section 9. Five tour comparisons and the clipping credit

Each improvement may have its own tour. The common residual is retained
with its sign. The estimates on the cuts and incidence fees that supply
the local lower bounds are separate graph obligations.
-/
noncomputable section
namespace Reservations.PairBudget
open Column RecursiveTSP TSPGap
set_option maxHeartbeats 1000000

structure Gains where
  skip : ℝ
  full : ℝ
  split : ℝ
  later : ℝ
  spokes : ℝ

def Gains.sum (g : Gains) :=
  ((P:ℝ)-24.55)*g.skip + 7.30*g.full + 13.51*g.split + 1.04*g.later + 2.70*g.spokes

structure Gains.Limits (g : Gains) (B : ℝ) : Prop where
  skip : g.skip ≤ B
  full : g.full ≤ B
  split : g.split ≤ B
  later : g.later ≤ B
  spokes : g.spokes ≤ B

theorem Gains.bound {g : Gains} {B : ℝ} (h : g.Limits B) : g.sum ≤ (P:ℝ)*B := by
  have hp : (0:ℝ) ≤ (P:ℝ) - 24.55 := by norm_num [P]
  have h' := mul_le_mul_of_nonneg_left h.skip hp
  unfold Gains.sum
  linarith only [h', h.full, h.split, h.later, h.spokes]

theorem Gains.tours {n : ℕ} {c : Vec n} (hc : IsMetric c) {D : ℝ} {g : Gains}
    (h : ∀ a ∈ [g.skip,g.full,g.split,g.later,g.spokes], TourAt c (3/2+D-a)) :
    g.Limits (3/2 - tourOpt c + D) := by
  have good (a : ℝ) (ha : a ∈ [g.skip,g.full,g.split,g.later,g.spokes]) :
      a ≤ 3/2 - tourOpt c + D := by linarith [tourOpt_le hc (h a ha)]
  constructor <;> apply good <;> simp

def M : ℝ := (P:ℝ) - 3.74
def fee : ℝ := M*ds*hp
def gapPay : ℝ := (A:ℝ) + 3.74*(ds:ℝ)/2

def residual (I E U : ℝ) := M*I/2-(A:ℝ)*(E+U)
def recovered (H gap I U N : ℝ) :=
  (P:ℝ)*u*H + (P:ℝ)*ds*gap/2 + M*(I-(ds:ℝ)*U)/2 - fee*N

theorem discarded (H gap I U N E : ℝ) :
    recovered H gap I U N -
    ((P:ℝ)*u*H + (A:ℝ)*E + gapPay*gap - fee*N + residual I E U) =
    M*((ds:ℝ)-Lminus)*(gap-U)/2 := by
  have eq : (A:ℝ) = M*(Lminus:ℝ)/2 := by
    unfold M A
    push_cast
    norm_num
  unfold recovered gapPay residual
  rw [eq]
  unfold M
  ring

theorem lower {H gap I U N E : ℝ} (hU : U ≤ gap) :
    (P:ℝ)*u*H + (A:ℝ)*E + gapPay*gap - fee*N + residual I E U ≤ recovered H gap I U N := by
  rw [← sub_nonneg, discarded]
  have hm : 0 ≤ M := by norm_num [M,P]
  have hd : (Lminus:ℝ) ≤ (ds:ℝ) := by exact_mod_cast (by decide +kernel : Lminus ≤ ds)
  exact div_nonneg (mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hd))
    (sub_nonneg.mpr hU)) (by norm_num)

/-- Local credit at removed children. -/
theorem removal_credit {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min (x+y) (hp:ℝ) ≤ min x (hp:ℝ) + min y (hp:ℝ) := by
  have p : (0:ℝ) ≤ hp := by exact_mod_cast domainChecks.1.le
  rcases le_total x (hp:ℝ) with a|a <;> rcases le_total y (hp:ℝ) with b|b <;>
    simp only [min_def] <;> split_ifs <;> linarith

/-- The residual-carrying estimate before maximizing prices. -/
theorem pair_total {g : Gains} {ε D H gap I U N Er Ek net : ℝ}
    (h : g.Limits (ε+D)) (hU : U ≤ gap)
    (localGain : net + recovered H gap I U N ≤ g.sum) :
    net + (A:ℝ)*Er - fee*N ≤
      (P:ℝ)*(ε+D-(u:ℝ)*H) - (A:ℝ)*Ek - gapPay*gap - residual I (Er+Ek) U := by
  have l := lower (H := H) (I := I) (E := Er+Ek) (N := N) hU
  linarith only [localGain,l,Gains.bound h]

end Reservations.PairBudget
