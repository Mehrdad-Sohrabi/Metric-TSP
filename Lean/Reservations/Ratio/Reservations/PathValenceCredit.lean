import Reservations.PathLowPressure

/-!
# The contribution of retained incidences at short strings
A child with a single retained edge cannot use two allowances.
The full credit applies to each such child even for an untested edge.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 3800000
set_option maxRecDepth 7400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H T : Labels q.final.card} {U : Piece n} {S : q.PriceSeed} {B : q.BlockTrees}

theorem retained_positive (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hu : U ∈ J ∩ q.ordinary) : 1 ≤ q.valence H U := by
  obtain ⟨hu,ho⟩ := mem_inter.mp hu
  obtain ⟨V,hv⟩ := card_pos.mp ((by decide : 0 < 2).trans_eq
    (q.ordinary_degree (mem_filter.mp hj).1 hu ho).symm)
  have hr := q.basis_join hh hj hu ho hv
  by_contra hn
  rw [q.neighbor_valence (hh.sub.trans inter_subset_right)] at hn
  have : V = U := by
    refine propagate_reachable hr (fun W => W = U) rfl ?_
    intro X Y hX he
    subst X
    exact (hn (card_pos.mpr ⟨Y,mem_filter.mpr ⟨he.2.2,he.1⟩⟩)).elim
  exact (mem_usable.mp hv).2.1.ne this.symm

theorem retained_total (hj : q.relevant J) (h : q.First H J) :
    (∑ U ∈ J ∩ q.ordinary, (q.valence H U:ℝ)) + q.cycles J =
      2*((J ∩ q.ordinary).card:ℝ) := by
  have hi := q.inside_count hj.1 h
  have hp := q.pool_count hj
  have hc := q.cycles_eq hj h.1
  have hs := q.pool_incidence h.1.sub
  exact_mod_cast (by omega :
    (∑ U ∈ J ∩ q.ordinary, q.valence H U) + q.cycles J = 2*(J ∩ q.ordinary).card)

theorem retained_rates : 3*wi ≤ qE + 1 ∧
    0 ≤ 3*wi - qE ∧ (3*wi-qE)*(Column.theta:ℝ) ≤ 0.275 := by
  norm_num [wi,Paths.Price.wi,Paths.Price.w₀,Column.k,Column.f,Column.cT,Column.sig,Column.ded,
    qE,Paths.Price.qE,Paths.Price.τ,Column.cQ,Column.zeta,Column.mu,Column.rho,Column.v,Column.B,
    Column.h,Column.fH,Column.theta,Column.R]

namespace HeavyDirections
variable (A : q.HeavyDirections J H T)

theorem held_valence (U) : (A.held U).card ≤ q.valence H U := by
  rw [held]
  refine le_trans card_image_le (card_le_card ?_)
  intro e he
  obtain ⟨he₀,rfl⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he₀,by rw [A.actual e he₀]; simp⟩

theorem spent_leaf (hx : x ∈ subtourLP n) (hu : U ∈ J ∩ q.ordinary)
    (hv : q.valence H U ≤ 1) : A.spent U ≤ 0 := by
  have hn := q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)
  have hs : A.testSlot U ≤ (A.tests U).card := by
    rw [testSlot]
    split
    next h => exact_mod_cast card_pos.mpr h
    exact Nat.cast_nonneg _
  have he : ((A.tests U).card:ℝ) + (A.untested U).card ≤ 1 := by
    exact_mod_cast (card_inter_add_card_sdiff (A.held U) (A.chosen U)).le.trans
      ((A.held_valence U).trans hv)
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hs,he]) hn

theorem retained_credit (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hh : Forest H (q.heavyPool J)) (hu : U ∈ J ∩ q.ordinary) :
    wi * (3*q.loss U) ≤ qE*q.loss U + (q.loss U - A.spent U) +
      0.275*((q.valence H U:ℝ)-1) := by
  have hn := q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)
  obtain ⟨ha,hb,hc⟩ := retained_rates
  rcases le_or_gt (q.valence H U) 1 with hv|hv
  · have hp : (1:ℝ) ≤ q.valence H U := by exact_mod_cast retained_positive hj hh hu
    linarith only [hp,A.spent_leaf hx hu hv,mul_le_mul_of_nonneg_right ha hn]
  have hp : (2:ℝ) ≤ q.valence H U := by exact_mod_cast hv
  have hl : q.loss U ≤ (Column.theta:ℝ) := (mem_filter.mp (mem_inter.mp hu).2).2.1
  linarith only [hp,hc,A.spent_le_loss hx hj hu,mul_le_mul_of_nonneg_left hl hb]

theorem retained_bill (hx : x ∈ subtourLP n) (hj : q.relevant J) (h : q.First H J) :
    wi*(3*q.hardLoss J) ≤ qE*q.hardLoss J + (q.hardLoss J - A.used) +
      0.275*(((J ∩ q.ordinary).card:ℝ)-q.cycles J) := by
  have hh := sum_le_sum (s:= J ∩ q.ordinary) fun _ hu => A.retained_credit hx hj.1 h.1 hu
  rw [q.hard_eq hj,blockLosses,used]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at hh
  linarith only [hh,retained_total hj h]

end HeavyDirections
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.retained_bill
