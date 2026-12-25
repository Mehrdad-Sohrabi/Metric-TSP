import Reservations.SiteFullBonus
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Applying the full head estimate at the actual small-member mass

The outgoing and incoming masses are those selected on the common tree.
The expression activeGain is the required gain compared to the ordinary
half incoming estimate. It is zero when the incoming volume is too small.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Exterior.Controls.Region Reservations.Directed Bands.Region.Schedule
set_option maxHeartbeats 2600000
set_option maxRecDepth 6800
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

theorem small_offer_bounds {i : Fin L.m} {p : ℝ} (hp : HighOfferAt L i p) :
    0 ≤ p ∧ p ≤ (Sites.U:ℝ) := by
  rcases hp with ⟨h,_⟩|⟨v,hv,he,l,_⟩
  · rw [h]
    exact ⟨le_rfl,small_price_facts.2.1⟩
  have h0 : (0:ℝ) ≤ Sites.aStar := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Sites.aStar)
  have hu : (Sites.U:ℝ) = 1-Incidence.paperPolicy.κ₀ := by
    change ((1-k0:ℚ):ℝ) = 1-(k0:ℝ)
    push_cast
    rfl
  refine ⟨h0.trans l.le,?_⟩
  rw [hu,he]
  exact sub_le_self _ ((L.localPlan _).prior_nonneg hx (L.in_plan i)
    ((L.localPlan _).highAssigned_mem hv).1 _)

theorem high_half_max (i : Fin L.m) :
    (chi:ℝ)*max 0 (HeadSite.halfExtra (smallEx L i)) + (Column.gamma:ℝ)/2*Column.phi*smallEx L i ≤
      highExteriorReturn L i := by
  rcases le_total 0 (HeadSite.halfExtra (smallEx L i)) with he|he
  · rw [max_eq_right he]
    exact high_half_return L i
  rw [max_eq_left he,mul_zero,zero_add,highExteriorReturn,
    endpoint_excess x _ (smallerEnd_spec L i).2 (high_small_nn L i)]
  have hl := phiBill_small_le (high_small_nn L i) (high_small_bound L i)
  rw [show φ = (Column.phi:ℝ) by norm_num [φ,Column.phi]] at hl
  have hn : (0:ℝ) ≤ (cQ:ℝ)*chi := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ*chi)
  have hp : (0:ℝ) ≤ Column.phi := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.phi)
  have hσ : (cStar:ℝ)*chi = (cQ:ℝ)*chi + Column.gamma := by
    exact_mod_cast (by decide +kernel : cStar*chi = cQ*chi+Column.gamma)
  rw [hσ]
  linarith only [mul_le_mul_of_nonneg_left hl hn,
    mul_nonneg gamma_nn (mul_nonneg hp (high_small_nn L i))]

def highGain (i : Fin L.m) (p : ℝ) :=
  if charged L rx i then activeGain (Sites.Low.coeff (exactSmall L rx i)) (smallEx L i) p else 0

def highRestoration (i : Fin L.m) :=
  if charged L rx i then (Column.gamma:ℝ)*HeadT1.restore (smallEx L i) else 0

theorem high_head_paid (i : Fin L.m) {p : ℝ} (hp : HighOfferAt L i p) :
    chargedHead L rx i p - highExteriorReturn L i ≤ highGain L rx i p -
      (chi:ℝ)*max 0 (HeadSite.halfExtra (smallEx L i)) - highRestoration L rx i := by
  have hd := high_half_max L i
  rw [chargedHead,highGain,highRestoration]
  by_cases hh : charged L rx i
  · simp only [ite_eq_left hh]
    have hj : 0 ≤ exactSmall L rx i := by
      apply (Rat.cast_le (K:=ℝ)).mp
      rw [Rat.cast_zero,exactSmall_cast]
      exact high_small_nn L i
    have hy : exactSmall L rx i ≤ Sites.y := by
      apply (Rat.cast_le (K:=ℝ)).mp
      rw [exactSmall_cast]
      exact high_small_bound L i
    have he := full_bonus_cast hj hy (small_offer_bounds L hp).2
    rw [exactSmall_cast] at he
    linarith only [he,hd,mul_le_mul_of_nonneg_left
      (HeadT1.restore_half (high_small_nn L i)) gamma_nn]
  simp only [ite_eq_right hh]
  have hφ : (0:ℝ) ≤ Column.phi := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.phi)
  linarith only [hd,mul_nonneg gamma_nn (mul_nonneg hφ (high_small_nn L i))]

variable {L} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
  {t l w : Fin L.m → ℝ} {C : ChildTrees D}

theorem high_bonus_settlement (H : (fundedRequests L p q t l w).Selection)
    (E : H.plan.Placed C) (ht : HighDirections L t) {i : Fin L.m} (hi : highSingle L i) :
    discountedSiteCost L rx p q t l i ≤
      (fundedRequests L p q t l w).ordinary i + H.fixed E i +
        (highGain L rx i (t i) - (chi:ℝ)*max 0 (HeadSite.halfExtra (smallEx L i)) -
          highRestoration L rx i) + residualHigh L rx i (l i) (w i) := by
  linarith only [charged_settlement rx H E ht hi,high_head_paid L rx i ((ht i).1 hi)]

end Reservations.Assembly
