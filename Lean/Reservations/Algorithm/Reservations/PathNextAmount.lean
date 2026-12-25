import Reservations.PathNextResidual

/-!
# §6.7. Retaining the exact paid allowances on a heavy path

The residual cost is at most 0.019071 per exceptional isolate even
after retaining the ordinary-loss and unused-allocation credits.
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

theorem actual_net (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hm : (q.marked J).card = 0) :
    P.localGap A G J + qE*q.hardLoss J + B.completionCap J + ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) +
      (1+Paths.Global.T)*M.freeLoss + q.bridgeCreditAt J ≤ ∑ U ∈ M.owners, M.rate U := by
  have g := M.path.g
  have hj := g.rel
  have hb := (mem_filter.mp hj.1).1
  have hc := P.discount_count hs hj.1 hj.2.1
  rw [g.components M.path.base] at hc
  have h₀ := min_le_left (P.openCost A G J) (P.countCost A J)
  have he := skip_eq_cycles hj M.path.base
  rw [M.path.zero,Nat.cast_zero] at he
  conv_rhs at h₀ =>
    rw [openCost,gross,credits,B.active_net hj.1 hj.2.1,rankCost,g.size,Nat.add_sub_cancel,
      g.components M.path.base,card_eq_zero.mp hm,show (P.discounted J).card = 0 by omega,he]
  simp only [Nat.cast_one,Nat.cast_zero,mul_zero,sum_empty] at h₀
  have ht := P.path_premium A G M hx hq
  rw [RegionalDirections.unused,TestBill.net,he,mul_zero] at ht
  have h₁ : B.prescribedLoss J + M.freeLoss ≤ P.baseBill A G J + q.hardLoss J +
      ∑ U ∈ M.owners, M.due U := by
    rw [baseBill,RegionalDirections.blockBill,dite_eq_left hj.1]
    exact M.ledger (A.blocks J hj.1) G hx hq (hsat J hj.1)
  rw [baseBill] at h₁
  rw [localGap,ite_eq_left hj.2,blockNet,RegionalDirections.unused,TestBill.net,he,mul_zero]
  simp only [MissBatch.rate,← mul_sum]
  linarith only [h₀,ht,mul_le_mul_of_nonneg_left h₁ tariff_values.2.1,
    B.refund_nn hb,q.pressureCredit_nn J,q.direct_nonneg hx hq hj.1,
    mul_nonneg qe_nonneg (q.hard_nn hx J)]

theorem amount (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hm : (q.marked J).card = 0) :
    P.localGap A G J + qE*q.hardLoss J + Paths.Global.T*M.freeLoss +
      (((q.isolates J).card:ℝ)-((∑ U ∈ M.doubles,
        ((q.stake (B.heavy J) (q.portion P.tree J) J U).card:ℝ))+M.singles.card))*((Column.R:ℝ)-1)
      ≤ (M.claims.card:ℝ)*0.019071 := by
  linarith only [P.actual_net A G M hx hq hs hsat hm,M.allocated hx hq,
    M.clipped_demand (B:=B) hx]

theorem amount_le (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hm : (q.marked J).card = 0) :
    P.localGap A G J + qE*q.hardLoss J + Paths.Global.T*M.freeLoss ≤
      (M.claims.card:ℝ)*0.019071 := by
  have h₀ : (∑ U ∈ M.doubles, ((q.stake (B.heavy J) (q.portion P.tree J) J U).card:ℝ)) +
      (M.singles.card:ℝ) ≤ (q.isolates J).card := by exact_mod_cast M.charge_count
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h₀)
    MissBatch.betaFacts.2.2.2.2.2.2.2.1)) (P.amount A G M hx hq hs hsat hm)

theorem short_unique (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (h : 0 < P.localGap A G J)
    (hm : (q.marked J).card = 0) (hc : B.completionCap J < 1)
    (small : P.failures J ≤ 7) :
    M.claims.card = 1 ∧ M.doubles.card = 1 ∧ M.owners.card = (q.isolates J).card := by
  obtain ⟨W,hw,hW⟩ := P.short_charge A G M hx hq hs hsat h hm
  have hc₀ : 1 ≤ M.claims.card := card_pos.mpr ⟨W,mem_filter.mpr ⟨hw,hW⟩⟩
  have hc₁ := M.claims_le hx
  have ht := (P.batch_obstruction A G M hx hq hs hsat h hm hc).1
  have h₀ : M.singles.card + 2*M.doubles.card ≤ P.failures J := M.lower
  have h₁ := M.count
  have h₂ := M.parts
  have h₃ : M.doubles.card = 1 := by omega
  have h₄ : M.claims.card = 1 := by omega
  refine ⟨h₄,h₃,?_⟩
  obtain ⟨U,g⟩ := M.pressured hx hw (M.short_unmet hx hw hW)
  have eq : M.doubles = {U} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr g.host) (by rw [h₃,card_singleton])).symm
  have hs' := P.amount A G M hx hq hs hsat hm
  rw [eq,sum_singleton,g.sole,card_singleton,Nat.cast_one,h₄,Nat.cast_one] at hs'
  by_contra hn
  have he : 2 + (M.singles.card:ℝ) ≤ (q.isolates J).card :=
    by exact_mod_cast (show 2 + M.singles.card ≤ (q.isolates J).card by omega)
  have hf := mul_nonneg MissBatch.rate_constants.2.2.2 (M.free_nn hx)
  have hh := mul_nonneg qe_nonneg (q.hard_nn hx J)
  have hh' := mul_le_mul_of_nonneg_right
    (show (1:ℝ) ≤ (q.isolates J).card-(1+M.singles.card) by linarith only [he])
    MissBatch.betaFacts.2.2.2.2.2.2.2.1
  linarith only [h,hs',hf,hh,hh',MissBatch.rate_constants.2.2.1]

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.short_unique
