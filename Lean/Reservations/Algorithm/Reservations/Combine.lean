import Reservations.SiteSum

/-! # Combining the path, incidence, head and payment inequalities -/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules
set_option maxHeartbeats 3500000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable {L : D.Schedules hx} {T K₀ : Finset (Label n)}

structure Charges (n : ℕ) where
  common : ℝ
  path : ℝ
  clock : ℝ
  fix : ℝ
  mid : ℝ
  deficit : ℝ
  comp : ℝ
  QOX : ℝ
  flow : ℝ
  plus : ℝ
  shared : ℝ
  acomp : ℝ
  tau : ℝ
  headSites : ℝ
  supply : ℝ
  pathSaving : ℝ
  pairSaving : ℝ
  qExt : ℝ
  pathChildren : Finset (Fin n) → ℝ
  headChildren : Finset (Fin n) → ℝ
  spokeChildren : Finset (Fin n) → ℝ

def Charges.amount (a : Charges n) (U : Finset (Fin n)) :=
  a.pathChildren U + a.headChildren U + a.spokeChildren U

theorem bill_add (hc : IsMetric c) (s : ℝ) (R₀ : Removed n) (a : Charges n) :
    bill hc s R₀ a.amount =
    bill hc s R₀ a.pathChildren + bill hc s R₀ a.headChildren + bill hc s R₀ a.spokeChildren := by
  simp only [bill,Charges.amount,mul_add,sum_add_distrib]

structure Comparisons (hc : IsMetric c) (K₀ : Finset (Label n)) (W : Realized L T)
    (r : Fin n) (a : Charges n) (F : ℝ) : Prop where
  mean : F ≤ a.common+(gamma:ℝ)*a.clock-(b:ℝ)/t*(mergeGap c x K₀ D.u+a.fix)
  restrict : a.common ≤ a.path+missingMass c x D.u/2
  fixed : a.mid + atSites L W.fixedLabel ≤ a.fix
  path : a.path ≤
    (Collection.invV:ℝ)*(3/2-tourOpt c) + overRate*overprice c x D.u
    - (Collection.invV:ℝ)*mergeGap c x K₀ D.u + (b:ℝ)/t*a.mid
    + (d:ℝ)*a.deficit - (R:ℝ)*a.comp + (cQ:ℝ)*a.QOX
    + (R:ℝ)*missingMass c x D.u/2 + ((k:ℝ)+sig)*chargeTotal hc D.u (roots c r)
    + atSites L (pathCharge W) - a.pathSaving + bill hc D.u L.removals a.pathChildren
    + (R:ℝ)*a.shared
  intervals : a.QOX ≤ a.acomp+a.plus+a.tau
  incidence : (d:ℝ)*a.deficit + (mu:ℝ)*gamma*a.flow - (R:ℝ)*a.comp +
      (a.supply+atSites L (outsideCharge L)) + (cQ:ℝ)*a.plus ≤
    (d:ℝ)*regionCost hc x r D.u + ((d:ℝ)+share+max (cQ:ℝ) 2.6)*missingMass c x D.u
      + (d:ℝ)*atSites L (Hsite L)
  head : (gamma:ℝ)*a.clock + (R:ℝ)*a.shared + (cQ:ℝ)*a.acomp ≤
    (mu:ℝ)*gamma*a.flow + 2*((cQ:ℝ)+gamma)*chargeTotal hc D.u (roots c r) +
    (extCost:ℝ)*a.qExt + (poleCost:ℝ)*(3/2-tourOpt c+precision) +
    (Ggap:ℝ)*skippedExcess hc x D.u + bill hc D.u L.removals a.headChildren + a.headSites
  pay : (cQ:ℝ)*a.tau + a.headSites ≤ atSites L (allowance L) + a.supply +
    a.pathSaving + a.pairSaving + bill hc D.u L.removals a.spokeChildren

theorem combine {hc : IsMetric c} {W : Realized L T} {r : Fin n} {a : Charges n} {F : ℝ}
    (h : Comparisons hc K₀ W r a F) :
    Before hc x K₀ D.u r L.removals a.amount a.qExt (Nsites L) (netNeed W a.pairSaving) F := by
  have gap : (Collection.gapMultiplier:ℝ) = (Collection.invV:ℝ)+(b:ℝ)/t := by
    simp [Collection.gapMultiplier,Collection.invV]
  have miss : (Collection.miss:ℝ) =
      (d:ℝ)+(1+(R:ℝ))/2+share+max (cQ:ℝ) 2.6+gamma := by
    unfold Collection.miss
    push_cast
    norm_num
  have rt : (Collection.rootCharge:ℝ) = (k:ℝ)+sig+2*((cQ:ℝ)+gamma) := by
    simp [Collection.rootCharge]
  have bt : 0 ≤ (b:ℝ)/t := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ b/t)
  have cq : 0 ≤ (cQ:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ)
  have ga : 0 ≤ (gamma:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ gamma)
  unfold Before
  dsimp only
  rw [bill_add,gap,miss,rt,netNeed]
  linear_combination h.mean + h.restrict + (mul_le_mul_of_nonneg_left h.fixed bt) +
    h.path + (mul_le_mul_of_nonneg_left h.intervals cq) + h.incidence + h.head + h.pay +
    fixed_sum W hc + (mul_nonneg ga (missing_nn hc hx D))

end Reservations.Grid
