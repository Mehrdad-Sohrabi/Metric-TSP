import Reservations.ProposalTodayPayment

/-!
# Ordinary and capped activation receipts

For an activated cap at width above 0.28 use whichever of the cap and
the ordinary activation is smaller. The target can be met even after
subtracting p times the excess, for any p at least three. These are
scalar estimates. The geometric input is the incoming width bound.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
open Column Assigned
set_option maxHeartbeats 5600000
set_option maxRecDepth 14000
variable {e u T t L l b r p I H : ℝ} {j : ℚ}

theorem ordinary_receipt (hj : 0 ≤ j) (he : j < 0.24) (hu : (j:ℝ) < u)
    (hi : u ≤ 1/2) (hT : 0 ≤ T) (hl : T < u-j) (L : ℝ) (ht : 0 ≤ t) :
    Paid j u T L t (Sites.Low.coeff j) 0 (Sites.Low.coeff j) := by
  obtain ⟨h₀,h₁⟩ := (bounds hj he).1
  exact ⟨h₀,le_rfl,h₁,(full_pay ht (ordinary_price hj he hu hi hT hl)).trans_eq
    (add_zero _).symm⟩

theorem capped_bounds (j : ℚ) : 0 ≤ (capped j:ℝ) ∧ (capped j:ℝ) ≤ 1 := by
  unfold capped;split_ifs <;> norm_num

theorem cap_transfer (he : 0 ≤ e) (hu : 0.28 < u) (lo : 0 ≤ r) (hi : r ≤ 1)
    (hb : b ≤ 1) (paid : 0.5-3*e ≤ r*(0.56-2*e))
    (hI : 2*u+e ≤ I) (hH : H ≤ 0.5) (hp : 3 ≤ p) :
    b*max 0 (H-p*e) ≤ r*max 0 (I-p*e) + max 0 (H-I) := by
  have val : H-p*e ≤ r*(I-p*e) := by
    have h1 := mul_le_mul_of_nonneg_left (show 0.56+e ≤ I by linarith) lo
    have h2 := mul_nonneg (sub_nonneg.mpr hi) (mul_nonneg (sub_nonneg.mpr hp) he)
    linarith only [h1,h2,hH,paid]
  have h3 := mul_le_mul_of_nonneg_left (le_max_right 0 (I-p*e)) lo
  have h4 := mul_nonneg lo (le_max_left 0 (I-p*e))
  exact (mul_le_of_le_one_left (le_max_left _ _) hb).trans ((max_le h4 (val.trans h3)).trans
    (le_add_of_nonneg_right (le_max_left _ _)))

theorem capped_receipt (hj : 0 ≤ j) (he : j < 0.14) (hu : (j:ℝ) < u)
    (hi : u ≤ 1/2) (hT : 0 ≤ T) (hl : T < u-j) (L : ℝ) (ht : 0 ≤ t) :
    ∃ r : ℝ, Paid j u T L t (capped j) 0 r ∧
      ∀ I H p : ℝ, 2*u+j ≤ I → H ≤ 0.5 → 3 ≤ p →
        (capped j:ℝ)*max 0 (H-p*j) ≤ r*max 0 (I-p*j) + max 0 (H-I) := by
  have hh : j < 0.24 := by linarith
  obtain ⟨hb,hb'⟩ := capped_bounds j
  by_cases h : (capped j:ℝ) ≤ (K:ℝ)*min (factorI j u T) (factorY j u T)
  · exact ⟨_,⟨hb,le_rfl,hb',(full_pay ht h).trans_eq (add_zero _).symm⟩,
      fun _ _ _ _ _ _ => low_credit hb hb'⟩
  have high := lt_of_not_ge (fun ha => h (cap_bonus hj he hu ha hT hl))
  have ordinary := ordinary_receipt hj hh hu hi hT hl L ht
  have bound := (ordinary_price hj hh hu hi hT hl).trans (le_of_not_ge h)
  have hv := (Rat.cast_le (K:=ℝ)).mpr (ordinary_large hj hh)
  push_cast at hv
  refine ⟨_,⟨ordinary.1,bound,hb',ordinary.2.2.2⟩,?_⟩
  exact fun _ _ _ hI hH hp =>
    cap_transfer (Rat.cast_nonneg.mpr hj) high ordinary.1 ordinary.2.2.1 hb' hv hI hH hp

theorem Paid.remainder (a : Paid e u T L t b p r) (hp : 0 ≤ p) (ht : 0 ≤ t)
    {F : ℝ} (hf : 0 ≤ F) (hh : F ≤ 1) :
    max 0 (b*(F*t)-(K:ℝ)*guaranteed e u T L t) ≤ (b-r)*(F*t) + p := by
  have h1 := mul_nonneg hf ht
  refine max_le (add_nonneg (mul_nonneg (sub_nonneg.mpr a.2.1) h1) hp) ?_
  linarith only [a.2.2.2,mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht hh) a.1]

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.capped_receipt
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Paid.remainder
