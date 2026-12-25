import Reservations.PathNextLedger

/-!
# §6.7. Recovering the actual premium on a heavy path

Since no heavy link is omitted, the unused premium supplies the
same multiplier on the actual signed deficits. The free incidence
at each nonowner is available to pay for an open interval.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

open Paths.Polygon.Problem (ρ)
namespace MissBatch
variable (M : q.MissBatch H T J)

theorem ledger (D : q.OrientedBlock J H T) (G : Edges n)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.dirs.Saturated) :
    (∑ e ∈ H, (1-q.cap e)) + M.freeLoss ≤
      (D.bill G).shared + q.blockLosses J + q.overcharge J - (D.bill G).dPlus +
      q.hardLoss J + ∑ U ∈ M.owners, M.due U := by
  have h := sum_le_sum (s:=J ∩ q.ordinary) fun _ hu => M.local_test D.dirs G D.bypass hx hq hu
  have h₁ : (∑ U ∈ J ∩ q.ordinary, ∑ e ∈ M.fiber U, (1-q.cap e)) =
      ∑ e ∈ H \ q.trialEdges T J, (1-q.cap e) :=
    sum_fiberwise_of_maps_to (g:=M.pick) (fun e he => (M.valid e he).owner) _
  have h₂ : (∑ U ∈ M.owners, M.due U) = ∑ U ∈ J ∩ q.ordinary, M.due U := by
    apply sum_subset M.sub
    intro U hu hn
    have he : M.fiber U = ∅ := not_nonempty_iff_eq_empty.mp fun h =>
      hn (mem_filter.mpr ⟨hu,h⟩)
    rw [due,he,sum_empty]
  have hf : M.free ⊆ J ∩ q.ordinary := sdiff_subset
  rw [sum_add_distrib,sum_add_distrib,D.dirs.tested_loss M.path.keeps hs,h₁,
    sum_inter_add_sum_sdiff,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hf,
    sum_add_distrib,sum_sub_distrib (s:=J ∩ q.ordinary),sum_add_distrib,sum_add_distrib,← mul_sum] at h
  rw [D.shared_total G hx M.path.g.rel.1,q.hard_eq M.path.g.rel,blockLosses,
    overcharge,freeLoss,h₂]
  simp only [OrientedBlock.bill]
  linarith only [h]

theorem free_nn (hx : x ∈ subtourLP n) : 0 ≤ M.freeLoss :=
  sum_nonneg fun _ h => q.loss_nn hx (q.ordinary_final (mem_inter.mp (mem_sdiff.mp h).1).2)

end MissBatch
namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)
  (M : q.MissBatch (B.heavy J) (q.portion P.tree J) J)

include M in
theorem path_premium (hx : x ∈ subtourLP n) (hq : q.Full) :
    Paths.Global.T * A.unused G J ≤ P.xp A G J := by
  have hj := M.path.g.rel
  have hh := (A.blocks J hj.1).simple_premium G S.book P.labels hx hq M.path.base.sub
  have hs := skip_eq_cycles hj M.path.base
  rw [M.path.zero,Nat.cast_zero] at hs
  have he : q.heavyPool J \ B.heavy J = ∅ := sdiff_eq_empty_iff_subset.mpr M.path.full_basis.ge
  rw [xp,show Paths.Global.T = ρ/(Column.v:ℝ) by simp [Paths.Global.T,Paths.Price.T,ρ],
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ v_pos.le
  rw [RegionalDirections.premiumGap,he,sum_empty,RegionalDirections.priorAt,dite_eq_left hj.1,
    RegionalDirections.unused,hs,mul_zero,BlockTrees.prescribedLoss]
  linarith only [hh]

theorem actual_rates (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hm : (q.marked J).card = 0) :
    P.localGap A G J + B.completionCap J + ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) +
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

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.actual_rates
