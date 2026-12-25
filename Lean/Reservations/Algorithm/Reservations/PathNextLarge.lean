import Reservations.PathNextThree

/-!
# §6.7. With three isolates a paired owner must have a large bond
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

variable (M : q.MissBatch (B.heavy J) (q.portion P.tree J) J)

theorem three_size (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (h : 0 < P.localGap A G J)
    (hm : (q.marked J).card = 0) (hc : B.completionCap J < 1)
    (hi : (q.isolates J).card = 3) :
    M.singles.card = 2 ∧ M.doubles.card = 1 ∧
    0.255 < ∑ U ∈ M.doubles, M.due U := by
  obtain ⟨he,hs₀⟩ := P.batch_obstruction A G M hx hq hs hsat h hm hc
  have hp := M.count
  have ho := M.parts
  have hs₂ : M.singles.card = 2 := by omega
  have hd₁ : M.doubles.card = 1 := by omega
  refine ⟨hs₂,hd₁,?_⟩
  have g := P.actual_rates A G M hx hq hs hsat hm
  have h₁ := mul_nonneg tariff_values.2.1 (M.free_nn hx)
  have h₂ := sum_le_sum (s:=M.singles) fun _ hu =>
    mul_le_mul_of_nonneg_left (M.single_cap hx hq hu) tariff_values.2.1
  change (∑ U ∈ M.singles, M.rate U) ≤ _ at h₂
  rw [sum_const,nsmul_eq_mul,hs₂,Nat.cast_ofNat] at h₂
  rw [hi,Nat.cast_ofNat,← sum_sdiff M.single_sub,← MissBatch.doubles] at g
  have h₃ : (∑ U ∈ M.doubles, M.rate U) =
      (1+Paths.Global.T)*(∑ U ∈ M.doubles, M.due U) := by rw [mul_sum];rfl
  have h₄ : 2*((1+Paths.Global.T)*(Column.f:ℝ)) + Paths.Global.T * 0.255 ≤
      3*((Column.R:ℝ)-1) := by
    norm_num [Paths.Global.T,Paths.Price.T,Column.R,Column.B,Column.f,Column.v,
      Column.zeta,Column.mu,Column.rho]
  by_contra! hl
  linarith only [h,g,h₁,h₂,h₃,h₄,M.double_total hx hc,q.bridgeCreditAt_nn hx M.path.g.rel.1,
    mul_le_mul_of_nonneg_left hl MissBatch.rate_constants.2.2.2]

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.three_size
