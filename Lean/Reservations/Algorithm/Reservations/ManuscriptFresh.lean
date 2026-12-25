import Reservations.ManuscriptScan

/-!
# Conditioning on the optional witness coin

An earlier slot is decided before the pass consults the word for the
current marked index. This also covers the two possible designations.
-/
noncomputable section
namespace Reservations.Selection.System.Descending
open Finset Parity Classical
set_option maxHeartbeats 1300000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    (δ : D.Descending) (hh : D.Distinct) [Fintype J]

theorem fresh {j k : J} (lt : D.ht k < D.ht j) (ds e : Bool) (ω ω' : TrialWords J)
    (he : ∀ a, a ≠ (j,ds) → ω a = ω' a) :
    D.pickedR (D.paperRule (δ.tests hh ω)) k e =
      D.pickedR (D.paperRule (δ.tests hh ω')) k e := by
  apply D.pickedR_rule_agreeP
  intro i hi b P
  have h : ω (i,b) = ω' (i,b) :=
    he (i,b) (fun eq => (ne_of_lt (hi.trans_lt lt)) (congrArg D.ht (congrArg Prod.fst eq)))
  have hw : (δ.tests hh ω).wit i b = (δ.tests hh ω').wit i b := by
    simp only [tests]
    split
    next hd =>
      cases hx : (D.doubled hh hd).some.supplement (D.forcedW (δ.red i b) i) with
      | none => simp only [Doubled.witnesses,hx]
      | some v =>
        cases v
        by_cases hω : TrialWords.includeExtra ω i b
        · have hω' : TrialWords.includeExtra ω' i b := by unfold TrialWords.includeExtra at *; rwa [← h]
          simp only [Doubled.witnesses,hx,hω,hω',↓reduceIte]
        · have hω' : ¬TrialWords.includeExtra ω' i b := by unfold TrialWords.includeExtra at *; rwa [← h]
          simp only [Doubled.witnesses,hx,hω,hω',↓reduceIte]
    rfl
  unfold paperRule
  rw [hw]; rfl

theorem third_paid (coord : D.Coordinates) {j t : J} (lt : D.ht t < D.ht j)
    (ds e : Bool)
    (inc : ∀ ω : TrialWords J, TrialWords.includeExtra ω j ds →
      D.value t e ∈ (δ.tests hh ω).wit j ds) :
    (5/16) * (15/128) ≤ ∑ ω, TrialWords.weight ω *
      (ind (D.value t e ∈ (δ.tests hh ω).wit j ds) *
        D.pickedR (D.paperRule (δ.tests hh ω)) t e) := by
  have h := mul_le_mul_of_nonneg_left (δ.acceptance hh coord t e) (show (0:ℝ) ≤ 5/16 by norm_num)
  rw [← TrialWords.independent j ds _ (δ.fresh hh lt ds e)] at h
  apply h.trans
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (TrialWords.weight_pos _).le
  apply mul_le_mul_of_nonneg_right (ind_imp (inc ω))
  apply div_nonneg _ samples_pos.le
  rw [← D.E_const 0 0]
  exact D.ev_mono 0 (fun _ => fair) _ fun _ => sum_nonneg fun _ _ => ind_nonneg _

theorem blocked (coord : D.Coordinates) {m k : J} (lt : D.ht k < D.ht m) (e : Bool) :
    3/64 ≤ ∑ ω, TrialWords.weight ω * (D.E 0 (fun x => (1 - miss (D.mark m) x) *
      D.massR (D.paperRule (δ.tests hh ω)) x (D.value k e)) / samples J) := by
  have hp := D.homAll_descP hh coord TrialWords.weight (δ.tests hh)
    (fun _ => (TrialWords.weight_pos _).le) TrialWords.weight_sum (δ.pass hh)
    (δ.singles hh) (δ.doubles hh) (δ.unrep hh) k e (D.mark_below m) (hh.nz m)
    (fun he => lt.ne (congrArg D.ht (hh.inj he).symm))
  unfold HomBoundP at hp
  simp_rw [← mul_div_assoc]
  rw [← sum_div]
  apply (le_div_iff₀ samples_pos).mpr
  linarith only [hp]

end Reservations.Selection.System.Descending
