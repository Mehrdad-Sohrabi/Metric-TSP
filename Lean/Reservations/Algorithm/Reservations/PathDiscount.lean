import Reservations.PathQuotes

/-!
# The chord discount in the search and triangle packing
-/
noncomputable section
namespace Reservations.Paths.Search
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph Polygon.Problem
set_option maxHeartbeats 1500000

variable {m n : ℕ} {F H : Labels m} {U : Fin m → Piece n} {x : Vec n} {stop : ℝ}
  {p : Vec m}

namespace Prices
variable (g : Prices F p stop)

def capped (e : Label m) := min ρ (g.connection e/(1-η))

theorem capped_range (e) : 0 ≤ g.capped e ∧ g.capped e ≤ ρ :=
  ⟨le_min rho_nn (div_nonneg (g.range _).1 eta_pos.le),min_le_left _ _⟩

theorem capped_self (i) : g.capped s(i,i) = 0 := by
  rw [capped,g.self,zero_div,min_eq_right rho_nn]

theorem capped_symmetric (i j) : g.capped s(i,j) = g.capped s(j,i) :=
  congrArg g.capped (Sym2.eq_swap ..)

theorem capped_contracted {i j} (he : s(i,j) ∈ F) (h : p s(i,j) = 0) (k : Fin m) :
    g.capped s(i,k) = g.capped s(j,k) := by rw [capped,capped,g.contracted he h]

end Prices

namespace Book
variable (Q : Book F U) (g : Prices F (Q.rate H stop) stop) {e : Label m}

def discount (e : Label m) : ℝ :=
  if e ∈ Q.chord then η*(Q.basic e+|Q.basic e-g.capped e|) else 0

theorem discount_nn (he : e ∈ F) : 0 ≤ Q.discount g e := by
  unfold discount
  split
  · exact mul_nonneg eta_nn (add_nonneg (Q.basic_range he).1 (abs_nonneg _))
  exact le_rfl

theorem covered (hd : e ∈ Q.chord) :
    μ*unitH (Q.basic e) (g.capped e) ≤ Q.discount g e := by
  rw [discount,ite_eq_left hd,unitH,mul_add,← mul_assoc,beta_eq,mul_add,← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left delta_le mu_nn).trans_eq beta_eq) (abs_nonneg _))

theorem label_discount (he : e ∈ F) {b} (hb : b ∈ labels U e) :
    g.connection e + Q.discount g e ≤ Q.a b + Q.u b/threshold := by
  have h := (g.bound he).trans (Q.rate_bound H stop he hb)
  obtain ⟨_,_,hu⟩ := Q.range _ he _ hb
  unfold raw at h
  unfold discount
  by_cases hc : e ∈ Q.chord
  · rw [ite_eq_left hc] at h ⊢
    rw [add_comm]
    exact le_sub_iff_add_le.mp (Triangle.discount threshold_pos threshold_gap hu
      eta_nn eta_le (Q.basic_min hb) (Q.basic_range he).2 h)
  rw [ite_eq_right hc] at h ⊢
  rw [add_zero]
  exact h.trans (add_le_add le_rfl (le_div_self hu threshold_pos
    (threshold_gap.trans (sub_le_self _ eta_nn))))

theorem adjacency_discount (hx : x ∈ subtourLP n) (he : e ∈ F) :
    Incidence.mass x U e*g.connection e+Incidence.mass x U e*Q.discount g e ≤
      Q.available x e := by
  rw [← mul_add,← Q.sum_mass x he,sum_mul]
  exact sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (Q.label_discount g he hb) (hx.1 b)

end Book
end Reservations.Paths.Search
