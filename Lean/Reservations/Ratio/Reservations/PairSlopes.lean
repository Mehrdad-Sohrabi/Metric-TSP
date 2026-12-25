import Reservations.SiteSum
import Reservations.PairPositive

/-!
# The signed baseline in the five pair comparisons

For a low or medium site the unclipped score is positive. For a high
site only the signed comparisons are needed to cover its fixed premium.
The difference between the two bounds is retained for later uses.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable (L : D.Schedules hx) {T : Finset (Label n)}

theorem small_excess (i : Fin L.m) (h : (L.trial i).z < (fH:ℝ)) :
    L.excess i ≤ (y:ℝ)+1 := by
  let a := L.trial i
  have he : a.eligible Incidence.paperPolicy := (L.selected i).eligible
  have hu : a.large ≤ 1 := by
    by_contra! gt
    have ha : Incidence.paperPolicy.aH ≤ 1 := by
      change (aH:ℝ) ≤ 1
      exact_mod_cast (by decide +kernel : aH ≤ 1)
    have hl := he.2.2
    rw [Incidence.Policy.threshold,ite_eq_right (not_le.mpr (ha.trans_lt gt)),
      ite_eq_right (not_le.mpr gt)] at hl
    exact h.not_ge hl
  have heq : a.left+a.right = L.excess i := by
    change cutSum x (L.U i)-2+(cutSum x (L.V i)-2) =
      cutSum x (L.U i)+cutSum x (L.V i)-4
    ring
  rw [← heq]
  rcases he.1 with l|r
  · exact add_le_add l ((le_max_right _ _).trans hu)
  · rw [add_comm]
    exact add_le_add r ((le_max_left _ _).trans hu)

theorem score_pos (i : Fin L.m) (h : (L.trial i).z < (fH:ℝ)) : 0 < L.score i := by
  have he := small_excess L i h
  have hz := (L.valid i).2.2.2
  unfold score
  norm_num [Column.f,Column.u,Column.ds,Column.rho,Column.y] at he hz ⊢
  linarith only [he,hz]

variable {L} (W : Realized L T)

theorem reserve_nn (i : Fin L.m) : 0 ≤ W.reserve i := by
  obtain ⟨_,_,_,hz⟩ := L.valid i
  have h₁ : 0 ≤ (f:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ f)
  have h₂ : (u:ℝ) ≤ rho := by exact_mod_cast (by decide +kernel : u ≤ rho)
  exact mul_nonneg (h₁.trans hz) (sub_nonneg.mpr (max_le (W.raw_bounds i).2 h₂))

def keepRate (z : ℝ) := if z < (fH:ℝ) then (P:ℝ) - (PairBudget.lowPayment:ℝ)
    else 0

def retained (i : Fin L.m) := keepRate (L.trial i).z * W.reserve i

theorem retained_nn (i : Fin L.m) : 0 ≤ retained W i := by
  refine mul_nonneg ?_ (reserve_nn W i)
  unfold keepRate
  split
  · exact_mod_cast (by decide +kernel : (0:ℚ) ≤ P-PairBudget.lowPayment)
  · exact le_rfl

theorem unit_credit (i : Fin L.m) :
    L.payment i + W.credit i + retained W i ≤
    ((P:ℝ)-24.55)*max 0 (L.score i + W.reserve i) + 24.55*(L.score i + W.reserve i) := by
  have hr := reserve_nn W i
  have hp : 0 ≤ (P:ℝ)-24.55 := by norm_num [P]
  unfold Bands.Schedules.payment Realized.credit retained keepRate
  by_cases h : (L.trial i).z < (fH:ℝ)
  · have ha := score_pos L i h
    rw [ite_eq_left h,ite_eq_left h,max_eq_left ha.le,max_eq_right (neg_nonpos.mpr ha.le),
      max_eq_right (add_nonneg ha.le hr)]
    exact le_of_eq (by ring)
  · have hh : (PairBudget.highPayment:ℝ) = 24.55 := by norm_num [PairBudget.highPayment]
    rw [ite_eq_right h,ite_eq_right h,hh]
    rcases le_total (L.score i) 0 with s|s
    · rw [max_eq_right s,max_eq_left (neg_nonneg.mpr s)]
      linarith only [mul_nonneg hp (le_max_left (0:ℝ) (L.score i + W.reserve i))]
    · rw [max_eq_left s,max_eq_right (neg_nonpos.mpr s),
        max_eq_right (add_nonneg s hr)]
      linarith only [mul_nonneg hp hr]

theorem price_credit (i : Fin L.m) :
    L.price i * (L.payment i + W.credit i + retained W i) ≤
    ((P:ℝ)-24.55)*max 0 (W.gain i) + 24.55*W.gain i := by
  have hp : 0 ≤ L.price i := (D.positive _).le
  rw [W.gain_eq,← mul_zero (L.price i),← mul_max_of_nonneg _ _ hp]
  linear_combination mul_le_mul_of_nonneg_left (unit_credit W i) hp

def baseline (H : ℝ) : PairBudget.Gains :=
  let full := (u:ℝ)*H + ∑ i, W.gain i
  ⟨(u:ℝ)*H + ∑ i, max 0 (W.gain i), full, full, full, full⟩

theorem base_credit (H : ℝ) :
    atSites L L.payment + atSites L W.credit + atSites L (retained W) + (P:ℝ)*u*H ≤
      (baseline W H).sum := by
  have h := sum_le_sum (s := univ) (fun i _ => price_credit W i)
  simp only [mul_add,sum_add_distrib,← mul_sum] at h
  unfold baseline atSites PairBudget.Gains.sum
  dsimp only
  linear_combination h

end Reservations.Grid
