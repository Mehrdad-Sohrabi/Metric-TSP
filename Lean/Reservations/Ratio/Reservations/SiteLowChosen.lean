import Reservations.SiteLowCount

/-! # The chosen-attachment inequality in §12

One contact pays all increments at its assigned member. The comparison
keeps the possible surcharge F exactly on assignments outside C₀.
The parameters λ and λ' of the manuscript need only satisfy
0 ≤ λ' ≤ 2γ. This covers selected, mixed and ordinary members.
-/
noncomputable section
namespace Reservations.Grid
open Column
set_option maxHeartbeats 1800000

def incrementCap (z : ℝ) := (cQ:ℝ)*(scQ:ℝ)*z
def contactCharge (z a e : ℝ) :=
  max (incrementCap z) (2*incrementCap z - ((cQ:ℝ)-a)*(1-3*z-e))

theorem contactCharge_cast (z a e : ℚ) :
    (Sites.Clambda z a e : ℝ) = contactCharge z a e := by
  unfold Sites.Clambda contactCharge incrementCap
  push_cast
  change max ((cQ:ℝ)*(scQ:ℝ)*z) (2*(cQ:ℝ)*(scQ:ℝ)*z - ((cQ:ℝ)-a)*(1-3*z-e)) = _
  ring_nf

theorem three_contact_discount {z T : ℝ} (hz : z < (k0:ℝ))
    (ht : 2-4*(k0:ℝ)-(theta:ℝ)-(aH:ℝ) ≤ T) :
    incrementCap z ≤ ((cQ:ℝ)-2*(gamma:ℝ)/3)*T := by
  have h1 : (0:ℝ) ≤ (cQ:ℝ)*scQ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ*scQ)
  have h2 : (0:ℝ) ≤ (cQ:ℝ)-2*(gamma:ℝ)/3 := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ-2*gamma/3)
  have h3 : (cQ:ℝ)*scQ*k0 ≤
      ((cQ:ℝ)-2*(gamma:ℝ)/3)*(2-4*(k0:ℝ)-(theta:ℝ)-(aH:ℝ)) := by
    exact_mod_cast (by decide +kernel : cQ*scQ*k0 ≤
      (cQ-2*gamma/3)*(2-4*k0-theta-aH))
  exact (mul_le_mul_of_nonneg_left hz.le h1).trans
    (h3.trans (mul_le_mul_of_nonneg_left ht h2))

theorem chosen_charge {k : ℕ} {z e t T I m : ℝ} (l : ℝ) (principal : Prop)
    [Decidable principal] (h1 : 1 ≤ k) (h3 : k ≤ 3) (h2 : principal → k ≤ 2)
    (hz0 : 0 ≤ z) (hz : z < (k0:ℝ)) (he : e ≤ (aH:ℝ)) (ht : 0 ≤ t) (hT : (k:ℝ)*t ≤ T)
    (hI : I + T ≤ (k:ℝ)*((scQ:ℝ)*z))
    (hc : (k:ℝ)*(1-z)-(1+z+e+(if principal then 0 else (theta:ℝ))) ≤ T)
    (hm : 0 ≤ m) (hm' : m ≤ 2*(gamma:ℝ)) :
    l*(1-z) - contactCharge z (m/2) e - (if principal then 0 else incrementCap z) ≤
      l*(1-z-t) - (m-l)*t - (cQ:ℝ)*I := by
  have hQ : (0:ℝ) ≤ cQ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ)
  have hγ : 2*(gamma:ℝ) ≤ (cQ:ℝ) := by exact_mod_cast (by decide +kernel : 2*gamma ≤ cQ)
  have hpos : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg k) ht).trans hT
  have hcost := mul_le_mul_of_nonneg_left hI hQ
  have hprior := mul_le_mul_of_nonneg_left hT hm
  have hF : incrementCap z ≤ contactCharge z (m/2) e := le_max_left _ _
  have hF2 : 2*incrementCap z - ((cQ:ℝ)-m/2)*(1-3*z-e) ≤ contactCharge z (m/2) e :=
    le_max_right _ _
  have hsave := mul_nonneg (sub_nonneg.mpr (hm'.trans hγ)) hpos
  have h3p := mul_nonneg (sub_nonneg.mpr hm') hpos
  interval_cases k
  · norm_num only [Nat.cast_one,one_mul] at hprior hcost hc
    by_cases hp : principal
    · rw [ite_eq_left hp]
      unfold incrementCap at hF
      linarith only [hcost,hprior,hF,hsave]
    · rw [ite_eq_right hp]
      have hq0 : (0:ℝ) ≤ scQ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ scQ)
      have nn := mul_nonneg (mul_nonneg hQ hq0) hz0
      unfold incrementCap at hF ⊢
      linarith only [hcost,hprior,hF,hsave,nn]
  · norm_num only [Nat.cast_ofNat] at hprior hcost hc
    by_cases hp : principal
    · rw [ite_eq_left hp] at hc ⊢
      have hweight : 0 ≤ (cQ:ℝ)-m/2 := by linarith only [hγ,hm',hQ]
      have hs := mul_le_mul_of_nonneg_left hc hweight
      unfold incrementCap at hF2
      linarith only [hcost,hprior,hF2,hs]
    · rw [ite_eq_right hp]
      unfold incrementCap at hF ⊢
      linarith only [hcost,hprior,hF,hsave,mul_nonneg hm hpos]
  · have hp : ¬principal := fun h => by have := h2 h; omega
    rw [ite_eq_right hp] at hc ⊢
    norm_num only [Nat.cast_ofNat] at hprior hcost hc
    have hh := three_contact_discount hz (T := T) (by linarith only [hc,hz,he])
    unfold incrementCap at hh hF ⊢
    linarith only [hcost,hprior,hF,h3p,hh]

end Reservations.Grid
