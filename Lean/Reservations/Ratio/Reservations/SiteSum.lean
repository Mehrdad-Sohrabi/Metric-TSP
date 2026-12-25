import Reservations.SiteCredits

/-!
# Summing the site payments and fixed credits

The weighted sum uses the price of the actual region at every site. No
assumption of equal prices or of a positive total site price is required.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable (L : D.Schedules hx) {T : Finset (Label n)}

def atSites (F : Fin L.m → ℝ) := ∑ i, L.price i * F i

def pathPrice (z : ℝ) := 2 + ((rho:ℝ)+B-z-(B:ℝ)*min 1 (max 0 (1-z-theta)/(h:ℝ))
    + (if 1-(theta:ℝ) ≤ z then (B:ℝ)-(chi:ℝ)*B else 0))/(v:ℝ)

def allowance (i : Fin L.m) :=
  let a := L.trial i
  L.payment i + (Br:ℝ)*L.excess i + (rho:ℝ)/v*(1-a.z)
    + (A:ℝ)*min (L.excess i) (hp:ℝ) - PairBudget.fee -
    (pathPrice a.z + 2*(d:ℝ)*(1+a.z)) - (d:ℝ)*L.excess i
    + Realized.lowAllowance L i

def Hsite (i : Fin L.m) := (L.trial i).H

theorem Hsite_eq (i : Fin L.m) :
    Hsite L i = 2*(1+(L.trial i).z)+L.excess i := by
  rw [Hsite,Incidence.Trial.H]
  have ht : (L.trial i).left + (L.trial i).right = L.excess i := by
    change cutSum x (L.U i)-2+(cutSum x (L.V i)-2) =
      cutSum x (L.U i)+cutSum x (L.V i)-4
    ring
  linarith only [ht]

variable {L} (W : Realized L T)

def pathCharge (i : Fin L.m) :=
  pathPrice (L.trial i).z - W.fixedLabel i/(v:ℝ)

def outsideCharge (L : D.Schedules hx) (i : Fin L.m) :=
  (rho:ℝ)/v*(L.trial i).b

def netNeed (extra : ℝ) := atSites L L.payment + atSites L W.credit + extra

theorem fixed_local (i : Fin L.m) :
    pathCharge W i + (d:ℝ)*Hsite L i + allowance L i - outsideCharge L i -
        (b:ℝ)/t*W.fixedLabel i ≤
      (Br:ℝ)*L.excess i + L.payment i + W.credit i +
        (A:ℝ)*min (L.excess i) (hp:ℝ) - PairBudget.fee := by
  rw [Hsite_eq]
  unfold pathCharge allowance outsideCharge
  dsimp only
  linear_combination W.fixed_credit i

def Nsites (L : D.Schedules hx) := ∑ i, L.price i

theorem fixed_sum (hc : IsMetric c) :
    atSites L (pathCharge W) + (d:ℝ)*atSites L (Hsite L) + atSites L (allowance L)
        - atSites L (outsideCharge L) - (b:ℝ)/t*atSites L W.fixedLabel ≤
      (Br:ℝ)*group hc x D.u L.removals 4 + atSites L L.payment + atSites L W.credit
        + (A:ℝ)*removedCap hc x D.u L.removals - PairBudget.fee*Nsites L := by
  rw [L.removal_total hc]
  have hA : 0 ≤ (A:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ A)
  apply le_trans _ (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left (L.cap_credit hc) hA)) le_rfl)
  unfold atSites Nsites
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (fixed_local W i) (D.positive (L.site i).level).le
  change L.price i * _ ≤ L.price i * _ at h
  linear_combination h

theorem missing_nn (hc : IsMetric c) (hx : x ∈ subtourLP n) (D : Bands c x) :
    0 ≤ missingMass c x D.u := by
  unfold missingMass
  refine mul_nonneg (by norm_num) (sum_nonneg fun e he => mul_nonneg ?_ (hx.1 e))
  unfold late
  split
  · exact nonneg_of_mul_nonneg_right ((meet_nn hc he).trans (base_bounds (shift_ok D) (meet_nn hc he)).2) (one_pos.trans mu_gt)
  · exact le_rfl

end Reservations.Grid
