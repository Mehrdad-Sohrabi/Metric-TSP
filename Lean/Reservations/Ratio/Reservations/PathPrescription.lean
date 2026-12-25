import Reservations.PathDiscount

/-!
# Buying actual labels on prescriptions
The averaged inequality is proved for a minimizing original label.
The positive deficit pays only the smaller of the average capped
premium and the chosen price.
-/
noncomputable section
namespace Reservations.Paths.Search
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph Polygon.Problem
set_option maxHeartbeats 1500000
variable {m n : ℕ} {F H : Labels m} {U : Fin m → Piece n} {x : Vec n} {stop : ℝ}

namespace Book
variable (Q : Book F U) {e : Label m}

def average (x : Vec n) (e : Label m) :=
  (∑ b ∈ labels U e, x b*Q.a b)/Incidence.mass x U e

def premium (b : Label n) := Q.a b+Q.u b

def correction (x : Vec n) (e : Label m) (b : Label n) :=
  max (1-Incidence.mass x U e) 0 * min (Q.average x e) (Q.premium b)

theorem prescribed (hx : x ∈ subtourLP n) (he : e ∈ F) (hz : threshold ≤ Incidence.mass x U e) :
    ∃ b ∈ labels U e, (∀ b' ∈ labels U e, Q.premium b ≤ Q.premium b') ∧
      Q.premium b ≤ Q.available x e + Q.correction x e b := by
  obtain ⟨b,hb,h⟩ := exists_min_image (labels U e) Q.premium (Q.exists_label _ he)
  refine ⟨b,hb,h,?_⟩
  have hz' := threshold_pos.trans_le hz
  have eq : Incidence.mass x U e*Q.average x e = ∑ b ∈ labels U e, x b*Q.a b :=
    mul_div_cancel₀ _ hz'.ne'
  have hq : 0 ≤ Q.average x e :=
    div_nonneg (sum_nonneg fun b hb => mul_nonneg (hx.1 b) (Q.range _ he _ hb).1) hz'.le
  have hu : 0 ≤ ∑ b ∈ labels U e, x b*Q.u b :=
    sum_nonneg fun b hb => mul_nonneg (hx.1 b) (Q.range _ he _ hb).2.2
  have ha : Incidence.mass x U e*Q.premium b ≤
      Incidence.mass x U e*Q.average x e+∑ b ∈ labels U e, x b*Q.u b := by
    rw [eq,← Q.sum_mass x he,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h _ hd) (hx.1 _)
  have hg := Accounting.prescribed hz threshold_pos hq hu ha
  rw [eq,sum_div,← sum_add_distrib] at hg
  simp only [premium,available,mul_add,← mul_div_assoc,correction] at hg ⊢
  exact hg

theorem purchased (he : e ∈ F) (hh : e ∉ H) (hs : Q.rate H stop e < stop) :
    ∃ b ∈ labels U e, Q.premium b ≤ Q.rate H stop e + if e ∈ Q.chord then η*ρ else 0 := by
  obtain ⟨b,hb,he'⟩ := Q.rate_attained H stop hh hs
  refine ⟨b,hb,?_⟩
  rw [he',raw,premium]
  by_cases hc : e ∈ Q.chord
  · rw [ite_eq_left hc,ite_eq_left hc]
    linarith only [mul_le_mul_of_nonneg_left (Q.range _ he _ hb).2.1 eta_nn]
  rw [ite_eq_right hc,ite_eq_right hc,add_zero]

end Book
end Reservations.Paths.Search
