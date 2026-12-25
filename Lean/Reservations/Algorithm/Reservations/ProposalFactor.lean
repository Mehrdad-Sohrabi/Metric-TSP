import Reservations.ProposalScale
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The analytic factor before the finite vertex calculations in §8
The same two probabilities yield the full and assigned factors. For
the assigned factor the witness masses have been restored, so its
input has l = 0.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small
set_option maxHeartbeats 3000000
set_option maxRecDepth 5800
variable {e a j u l m M A d R : ℝ} {v w : Pole} (D : Input e a j u l v w)

def factor (e u A m M R : ℝ) :=
  retention * (h m + h M) * R / (1-A/(u-e))

def factorI (e u T : ℝ) :=
  let m := u-T-e/2
  factor e u T m (1-u-e/2) (max (margin1 e e u T m) (margin2 e u m))

def factorY (e u T : ℝ) :=
  factor e u 0 u (max (u+e/2) (1-u-e-T)) (margin1 e (min e (1-2*u)) u 0 u)

def fullI (e u T ξ : ℝ) :=
  let m := u-T-e/2
  factor e u T m (1-u-e/2) (max (assigned1 e u T m) (assigned2 e u m ξ))

def fullY (e u T : ℝ) :=
  factor e u 0 u (max (u+e/2) (1-u-e-T)) (assigned1 e u 0 u)

include D in
theorem use_factor (W : Window e m M v.p.mass w.p.mass) (hm : 0 ≤ m)
    (hA : 0 ≤ A) (hA' : A ≤ total v w) (hd : d = t e u v w + A)
    (h : coefficient d v w * R ≤ fullTerm e a v w) :
    t e u v w * factor e u A m M R ≤ fullTerm e a v w := by
  have hu := sub_pos.mpr D.e_lt
  have hs := D.eligible.le
  have hd' : d ≤ u-e := by linarith only [hd,hA',D.d_upper]
  have hden : 0 < 1 - A/(u-e) := sub_pos.mpr ((div_lt_one hu).mpr (hA'.trans_lt D.T_bound))
  have h₁ : t e u v w ≤ d * (1-A/(u-e)) := by
    have h' : d*(A/(u-e)) ≤ A := by
      rw [← mul_div_assoc,div_le_iff₀ hu]
      exact (mul_comm d A).trans_le (mul_le_mul_of_nonneg_left hd' hA)
    linarith only [hd,h']
  have h₂ := add_nonneg (h_nn hm) (h_nn (hm.trans W.floor))
  rw [factor,← mul_div_assoc,div_le_iff₀ hden]
  rcases le_total 0 R with hr|hr
  · have h₃ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg
      (mul_nonneg retention_pos.le h₂) hr)
    have h₄ := mul_le_mul_of_nonneg_right W.pair
      (mul_nonneg (mul_nonneg (mul_nonneg retention_pos.le (show 0 ≤ d by linarith only [hs,hA,hd]))
        hr) hden.le)
    unfold coefficient at h
    linarith only [h₃,h₄,mul_le_mul_of_nonneg_right h hden.le]
  exact (mul_nonpos_of_nonneg_of_nonpos hs
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg retention_pos.le h₂) hr)).trans
      (mul_nonneg D.value_nn hden.le)

include D in
theorem scale_assigned (hm : 0 ≤ A) (hd : 0 ≤ d) (hl : l = 0)
    (h : coefficient d v w * firstW e a u l A (weight m) ≤ v.term w + w.term v) :
    coefficient d v w * assigned1 e u A m ≤ fullTerm e a v w := by
  rw [hl] at h
  refine (mul_le_mul_of_nonneg_left (assigned_first D.cap D.a_le D.a0 D.u0 hm m)
    (D.coeff_nn hd)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (pb_nn D.cap D.a_le)

include D in
theorem CaseI.factor_bound (B : CaseI e a u l v w) :
    t e u v w * factorI e u (total v w) ≤ fullTerm e a v w := by
  have hd := add_nonneg D.eligible.le (total_nn v w)
  refine use_factor D (B.window D) (by linarith only [D.T_bound,D.e0])
    (total_nn v w) (le_refl _) rfl ?_
  rw [mul_max_of_nonneg _ _ (D.coeff_nn hd)]
  refine max_le (scale_first D hd D.a_le le_rfl (B.first D)) ?_
  have hn : 0 ≤ secondW e u (1/4) (weight (u-total v w-e/2)) := by
    unfold secondW
    linarith only [D.e_lt,D.e0,mul_nonneg (weight_range (u-total v w-e/2)).1 D.e0]
  rw [margin2,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (B.second_plain D) (pb_nn D.cap le_rfl) |>.trans
    (mul_le_mul_of_nonneg_right (pb_anti D.a_le) (by
      exact (mul_nonneg (D.coeff_nn hd) hn).trans (B.second_plain D)))

include D in
theorem CaseY.factor_bound (B : CaseY e a j u v w) :
    t e u v w * factorY e u (total v w) ≤ fullTerm e a v w := by
  exact use_factor D (B.window D) D.u0 le_rfl (total_nn v w) (add_zero _).symm
    (scale_first D D.eligible.le (le_min D.a_le (B.a_max D)) (min_le_left _ _) (B.first D))

include D in
theorem CaseI.full_bound (B : CaseI e a u l v w) (hl : l = 0)
    {ξ : ℝ} (hk : (e ≤ 0.20 ∧ ξ = 0.10) ∨ ξ = 0.12) :
    t e u v w * fullI e u (total v w) ξ ≤ fullTerm e a v w := by
  have hd := add_nonneg D.eligible.le (total_nn v w)
  refine use_factor D (B.window D) (by linarith only [D.T_bound,D.e0])
    (total_nn v w) (le_refl _) rfl ?_
  rw [mul_max_of_nonneg _ _ (D.coeff_nn hd)]
  refine max_le (scale_assigned D (total_nn v w) hd hl (B.first D)) ?_
  refine (mul_le_mul_of_nonneg_left
    (assigned_second D.e0 D.cap D.a_le D.u0 D.share _ hk) (D.coeff_nn hd)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (B.second_full D hl) (pb_nn D.cap D.a_le)

include D in
theorem CaseY.full_bound (B : CaseY e a j u v w) (hl : l = 0) :
    t e u v w * fullY e u (total v w) ≤ fullTerm e a v w := by
  exact use_factor D (B.window D) D.u0 le_rfl (total_nn v w) (add_zero _).symm
    (scale_assigned D le_rfl D.eligible.le hl (B.first D))

end Reservations.Exterior.Proposals.Small
#print axioms Reservations.Exterior.Proposals.Small.CaseI.factor_bound
#print axioms Reservations.Exterior.Proposals.Small.CaseY.factor_bound
#print axioms Reservations.Exterior.Proposals.Small.CaseI.full_bound
#print axioms Reservations.Exterior.Proposals.Small.CaseY.full_bound
