import Reservations.ProposalTodayFraction

/-!
# The capped table incurs no omitted exterior payment

Some entries of the capped and assigned columns coincide. Equality
of rates can therefore never justify a leak charge when the incoming
request itself is within the capped range.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
open Column
set_option maxHeartbeats 4600000
set_option maxRecDepth 14500

def Simple (e b m : ℝ) :=
  ∃ j : ℚ, e = (j:ℝ) ∧ (b = 0 ∨ b = (Sites.Low.coeff j:ℝ) ∨ b = (capped j:ℝ) ∧ m ≤ 0.5)

variable {e b m I r u T L t F : ℝ} {j : ℚ}

theorem simple_target (hc : Simple e b m) : target e b m = m := by
  obtain ⟨j,rfl,h|h|⟨_,hm⟩⟩ := hc
  · have hp : ¬premium j b := by
      rintro ⟨q,hq,hb⟩
      exact hb.not_ge (h.trans_le (full_nn q))
    have ha : ¬assigned j b := fun ⟨q,hq,hb,_⟩ => hp ⟨q,hq,hb⟩
    rw [target,ite_eq_right ha,ite_eq_right hp]
  · have hp : ¬premium j b := by
      rintro ⟨q,hq,hb⟩
      have eq : j = q := Rat.cast_injective (α:=ℝ) hq
      subst q
      exact hb.not_ge h.le
    have ha : ¬assigned j b := fun ⟨q,hq,hb,_⟩ => hp ⟨q,hq,hb⟩
    rw [target,ite_eq_right ha,ite_eq_right hp]
  exact target_of_ge hm

theorem simple_price (hc : Simple e b m) (hb : 0 ≤ b)
    (h : obstruction e u T (fraction e b m I)) (hm : m ≤ I) (hi : 2*u+e ≤ I)
    (ht : 0 ≤ t) (hF : F ≤ 1) :
    max 0 (fraction e b m I * (F*t) - (K:ℝ)*guaranteed e u T L t) ≤ 0 := by
  have h' : obstruction e u T b := by
    obtain ⟨hn,he,hu,h₂,h₀,hl,hp⟩ := h
    exact ⟨hn,he,hu,h₂,h₀,hl,hp.trans_le (fraction_le _ hb hm)⟩
  obtain ⟨j,rfl,hc⟩ := hc
  have above := ordinary_clear h'
  rcases hc with h₀|h₀|⟨h₀,hk⟩
  · exact (above.not_ge (h₀.trans_le (full_nn j))).elim
  · exact (above.not_ge h₀.le).elim
  have hp := (full_nn j).trans_lt above
  have he : j < 0.14 := by
    by_contra! hu
    have z : capped j = 0 := by unfold capped;split_ifs <;> first | rfl | linarith
    rw [h₀,z,Rat.cast_zero] at hp
    exact lt_irrefl _ hp
  obtain ⟨hn,_,hu,h₂,h₁,hl,_⟩ := h'
  obtain ⟨r,pay,credit⟩ := capped_receipt (Rat.cast_nonneg.mp hn) he hu h₂ h₁ hl L ht
  rw [← h₀] at pay credit
  have cr := credit I m (3+(Column.phi:ℝ)) hi hk (by norm_num [Column.phi])
  rw [max_eq_left (sub_nonpos.mpr hm),add_zero] at cr
  have hr : fraction j b m I ≤ r :=
    fraction_min pay.1 (by rw [target_of_ge hk]; exact cr)
  refine max_le le_rfl (sub_nonpos.mpr ?_)
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht hF)
    (fraction_nonneg j m I hb)).trans ((mul_le_mul_of_nonneg_right hr ht).trans
      (pay.2.2.2.trans_eq (add_zero _)))

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.simple_price
