import Reservations.PathRecovery

/-!
# Direct dual probabilities for the triangle inequality in §6

A witness may occur at the middle of a triangle or at its outer end
with the same orientation. The smaller of the two probability ceilings
meets either requirement. The inequality for the score follows by
putting all capacity into the corresponding role in local_price.
-/
noncomputable section
namespace Reservations.Paths.Coupling
open Finset Classical Polygon.Problem
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

structure Ticket where
  w : ℝ
  p : ℝ
  a : ℝ
  b : ℝ
  retained : Prop
  weight : 0 ≤ w ∧ w ≤ fh
  pre : 0 ≤ p ∧ p ≤ ρ
  post : 0 ≤ a ∧ a ≤ ρ
  gain : 0 ≤ b ∧ b ≤ a

theorem rate_cap : (1:ℝ)/5 ≤ ζ - A₀*ρ ∧ ζ ≤ 2/5 ∧ 3*ζ-1 = A₀*ρ := by
  norm_num [A₀,α,ζ,ρ,Column.zeta,Column.mu,Column.rho,Price.α]

namespace Ticket
variable (r : Ticket)
def credit := (if r.retained then A₀ else 1)*r.w*(ρ-r.p)
def score := test r.w r.a r.b
def tax := (τ*ρ-β*r.b)*bonus r.w r.b
def same := ζ-A₀*r.a + τ*(r.a-r.b)
def mid := if r.retained then ζ-A₀*(ρ-r.p) else ζ
def prob := min r.same r.mid

theorem b_range : 0 ≤ r.b ∧ r.b ≤ ρ :=
  ⟨r.gain.1,r.gain.2.trans r.post.2⟩

theorem bonus_nn : 0 ≤ bonus r.w r.b :=
  mul_nonneg (sub_nonneg.mpr (r.weight.2.trans fh_lt.le)) r.gain.1

theorem score_nn : 0 ≤ r.score :=
  add_nonneg (mul_nonneg (add_nonneg zero_le_one r.post.1) r.weight.1) r.bonus_nn

theorem tax_nn : 0 ≤ r.tax :=
  mul_nonneg (sub_nonneg.mpr (mul_le_mul beta_le r.b_range.2 r.gain.1 tau_nn)) r.bonus_nn

theorem prob_le : r.prob ≤ ζ := by
  refine le_trans (min_le_right ..) ?_
  rw [mid]
  split
  · exact sub_le_self _ (mul_nonneg (zero_le_one.trans a_ge) (sub_nonneg.mpr r.pre.2))
  exact le_rfl

theorem range : 1/5 ≤ r.prob ∧ r.prob ≤ 2/5 := by
  have h := zero_le_one.trans a_ge
  have low := rate_cap.1
  refine ⟨low.trans (le_min ?_ ?_),r.prob_le.trans rate_cap.2.1⟩
  · exact (sub_le_sub_left (mul_le_mul_of_nonneg_left r.post.2 h) _).trans
      (le_add_of_nonneg_right (mul_nonneg tau_nn (sub_nonneg.mpr r.gain.2)))
  rw [mid]
  split
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_self _ r.pre.1) h) _
  exact sub_le_self _ (mul_nonneg h rho_nn)

theorem base : r.w*(ρ-r.p) ≤ r.credit := by
  by_cases hm : r.retained
  · rw [credit,ite_eq_left hm]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left r.weight.1 a_ge) (sub_nonneg.mpr r.pre.2)
  rw [credit,ite_eq_right hm,one_mul]

theorem outer_budget : ζ*r.w + r.tax ≤ r.same*r.score + r.credit := by
  have ht := local_price r.weight r.b_range r.post r.pre
    (rfl : bonus r.w r.b = _) (rfl : r.score = test r.w r.a r.b)
    (l:=0) le_rfl r.score_nn (zero_add _).le
  rw [ite_eq_right (lt_irrefl _)] at ht
  unfold same tax
  linarith only [r.base,ht]

theorem middle_budget : ζ*r.w + r.tax ≤ r.mid*r.score + r.credit := by
  have ht {l r₀ : ℝ} := local_price (l:=l) (r:=r₀) r.weight r.b_range r.post r.pre
    (rfl : bonus r.w r.b = _) (rfl : r.score = test r.w r.a r.b)
  unfold mid tax
  by_cases h : r.retained
  · have hb := ht r.score_nn (r₀:=0) le_rfl (add_zero _).le
    have aux : (if 0 < r.score then A₀ else 1)*r.w*(ρ-r.p) ≤ r.credit := by
      split
      · rw [credit,ite_eq_left h]
      rw [one_mul]
      exact r.base
    rw [ite_eq_left h]
    linarith only [hb,aux]
  have hb := ht (l:=0) le_rfl (r₀:=0) le_rfl (by simpa using r.score_nn)
  rw [ite_eq_right h]
  rw [ite_eq_right (lt_irrefl _)] at hb
  linarith only [hb,r.base]

theorem paid : ζ*r.w + r.tax ≤ r.prob*r.score + r.credit := by
  rw [prob]
  rcases le_total r.same r.mid with h|h
  · rw [min_eq_left h]; exact r.outer_budget
  rw [min_eq_right h]; exact r.middle_budget

theorem missing {π y : ℝ} (hp : 0 ≤ π ∧ π ≤ ρ) (hy : 0 ≤ y ∧ y ≤ ρ)
    (low : π ≤ ρ-r.b) :
    bonus r.w r.b * unitH π y ≤ r.tax := by
  have hgap : |π-y| ≤ ρ := abs_le.mpr (by constructor <;> linarith)
  have h₁ := mul_le_mul_of_nonneg_left low beta_nn
  have h₂ := mul_le_mul_of_nonneg_left hgap delta_nn
  have hh : unitH π y ≤ τ*ρ-β*r.b := by
    unfold unitH
    rw [← tau_eq]
    linarith only [h₁,h₂]
  rw [tax,mul_comm]
  exact mul_le_mul_of_nonneg_right hh r.bonus_nn

theorem triangle {s t : Ticket} {H : ℝ} (isMid : s.retained) (next : r.a = s.p)
    (price : τ*(r.a-r.b) ≤ H) :
    r.prob + s.prob + t.prob ≤ 1 + H := by
  have h : r.prob ≤ ζ-A₀*r.a+τ*(r.a-r.b) := min_le_left .. 
  have k : s.prob ≤ ζ-A₀*(ρ-s.p) := by
    have hl : s.prob ≤ s.mid := min_le_right ..
    rwa [mid,ite_eq_left isMid] at hl
  rw [← next] at k
  linarith only [rate_cap.2.2,h,k,t.prob_le,price]

end Ticket
end Reservations.Paths.Coupling
#print axioms Reservations.Paths.Coupling.Ticket.paid
#print axioms Reservations.Paths.Coupling.Ticket.triangle
