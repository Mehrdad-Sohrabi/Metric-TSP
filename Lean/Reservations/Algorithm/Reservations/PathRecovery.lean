import Reservations.PathRecover

/-!
# Global triangle recovery with the exact rate column
The hard/soft selection is an actual finite set. Its score and the
charges on distinct predecessors and soft edges pay ζ times the total
weight of the surviving tests.
-/
noncomputable section
namespace Reservations.Paths.Polygon.Problem
open Finset Classical
set_option maxHeartbeats 3000000

variable {P : Problem}

theorem local_price {w b a x E S l r : ℝ}
    (hw : 0 ≤ w ∧ w ≤ fh) (hb : 0 ≤ b ∧ b ≤ ρ)
    (ha : 0 ≤ a ∧ a ≤ ρ) (hx : 0 ≤ x ∧ x ≤ ρ)
    (he : E = bonus w b) (hs : S = test w a b) (hl : 0 ≤ l) (hr : 0 ≤ r) (hsum : l+r ≤ S) :
    A₀*(l*(ρ-x)+r*a) ≤
      (if 0 < l then A₀ else 1)*w*(ρ-x) + ζ*(S-w) +
        τ*r*(a-b) - (τ*ρ-β*b)*E := by
  have hm : μ = 1+ρ := by unfold μ ρ; exact_mod_cast (by decide +kernel : Column.mu = 1 + Column.rho)
  have hc : 0 ≤ ζ/μ := by
    unfold ζ μ
    exact_mod_cast (by decide +kernel : 0 ≤ Column.zeta/Column.mu)
  have hc' : ζ/μ*μ = ζ := by
    unfold ζ μ
    exact_mod_cast (by decide +kernel : Column.zeta/Column.mu*Column.mu = Column.zeta)
  have hrel : τ+ζ/μ = A₀ := by
    simp only [A₀,α,τ,ζ,μ]
    exact_mod_cast (by decide +kernel : Price.τ₁ + Column.zeta/Column.mu = 1+Price.α)
  have h₁ : (A₀+τ)*ρ ≤ ζ := by
    simp only [A₀,α,τ,ζ,ρ]
    exact_mod_cast (by decide +kernel : (1+Price.α+Price.τ₁)*Column.rho ≤ Column.zeta)
  have h₂ : (A₀+(τ-β))*ρ+τ*μ*fh/(1-fh) ≤ ζ := by
    simp only [A₀,α,τ,ζ,ρ,μ,β,fh]
    exact_mod_cast (by decide +kernel : (1+Price.α+(Price.τ₁-Price.β))*Column.rho+
      Price.τ₁*Column.mu*Column.fH/(1-Column.fH) ≤ Column.zeta)
  exact Triangle.local_recovery hw.1 hw.2 fh_lt hb.1 hb.2 ha.1 ha.2 hx.1 hx.2 hm
    a_ge hc hc' beta_nn beta_le hrel h₁ h₂ he (by rw [he];exact hs) hl hr hsum

namespace Geometry
variable (g : Geometry P)

theorem reserve_bound (p : P.Tri → ℝ) (i : P.Vertex) :
    (if 0 < role p g.middle i then A₀ else 1)*g.w i*(ρ-g.pre i) ≤ g.reserve i := by
  have hi : (if 0 < role p g.middle i then A₀ else 1) ≤
      (if ∃ t, g.middle t = i then A₀ else 1) := by
    by_cases ht : ∃ t, g.middle t = i
    · rw [ite_eq_left ht]
      split
      · exact le_rfl
      · exact a_ge
    have hh : role p g.middle i = 0 :=
      sum_eq_zero fun t _ => ite_eq_right fun h => ht ⟨t,h⟩
    rw [hh,ite_eq_right (lt_irrefl _),ite_eq_right ht]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi (g.w_range i).1)
    (sub_nonneg.mpr (g.pre_range i).2)

theorem recovered {p : P.Tri → ℝ} (hp : Packing.Feasible P.uses P.cap p) :
    A₀*ρ*(∑ t, p t) ≤ (∑ i, g.reserve i) + ζ*(P.total-∑ i, g.w i) + ∑ e, g.covered e := by
  have hprice (i : P.Vertex) :
      A₀ * (role p g.middle i * (ρ-g.pre i) + role p g.same i * g.post i) ≤
      g.reserve i + ζ*(P.weight i.val-g.w i) +
      τ*role p g.same i*(g.post i-g.gain i) - g.charge i := by
    have h := local_price (g.w_range i) (g.gain_range i) (g.post_range i) (g.pre_range i)
      (show g.E i = bonus (g.w i) (g.gain i) from rfl) (g.weight i)
      (role_nn hp g.middle i) (role_nn hp g.same i) (pair_budget hp g.usedM g.usedS g.apart i)
    unfold charge
    linarith only [h,g.reserve_bound p i]
  have hh := sum_le_sum (s := univ) (fun i _ => hprice i)
  have hsum :
      (∑ i, (role p g.middle i * (ρ-g.pre i) + role p g.same i * g.post i)) =
      ρ*(∑ t, p t) := by
    rw [sum_add_distrib,role_formula p g.middle (fun i => ρ-g.pre i),role_formula p g.same g.post,
      ← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun t _ => by rw [g.shared]; ring
  rw [← mul_sum,hsum,sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_sub_distrib] at hh
  unfold total
  linarith only [hh,g.aggregate hp]

theorem selection :
    ∃ A, P.stable A ∧ (∀ B, P.stable B → P.score B ≤ P.score A) ∧
      ζ*(∑ i, g.w i) ≤ P.score A + (∑ i, g.reserve i) + ∑ e, g.covered e := by
  obtain ⟨A,hA,hmax,p,hp,h⟩ := P.packing
  have hrate : ζ ≤ 2/5 := by norm_num [ζ,Column.zeta,Column.mu,Column.rho]
  have hlink : 3*ζ-1 = A₀*ρ := by
    simp only [A₀,α,ζ,ρ]
    exact_mod_cast (by decide +kernel : 3*Column.zeta-1 = (1+Price.α)*Column.rho)
  exact ⟨A,hA,hmax,Triangle.packing_recovery (total_capacity hp) hrate hlink h (g.recovered hp)⟩

end Geometry
end Reservations.Paths.Polygon.Problem
