import Reservations.PathAdvanceSenders
import Reservations.PathNextAmount

/-!
# §6.7. Cap a sender's contribution across all claims

One single owner can supply at most ε in total. Each short leaf deducts
at least 2ε−0.019071 from its double owner's fee. Taking this estimate
together with the per-leaf one gives at most one charge of 0.019071
per two singles and one double, hence per four failures and three isolates.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
open Paths.Price (eps z₀)
set_option maxHeartbeats 3900000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {V U W : Piece n}
  {H T : Labels q.final.card}

namespace MissBatch
variable (M : q.MissBatch H T J)

theorem Pressed.double_offset {M : q.MissBatch H T J} (h : M.Pressed U W) :
    (∑ V ∈ M.doubles, M.doubleFee V W) + (2*(eps:ℝ)-0.019071) ≤ q.bond q.F U W := by
  have hd := M.paired_demand h.host h.owns
  rw [demand,h.sole,card_singleton,paired,ite_eq_left rfl,duo] at hd
  obtain ⟨_,hh,_,hc,_⟩ := pay_limits
  rcases max_choice 0 ((1+Paths.Global.T)*min (2*(Column.f:ℝ)) (q.bond q.F U W)-
      ((Column.R:ℝ)-1)) with e|e
  · rw [e] at hd
    linarith only [hd,hh,h.large]
  rw [e] at hd
  have h₁ := min_le_right (2*(Column.f:ℝ)) (q.bond q.F U W)
  have h₂ := mul_le_mul_of_nonneg_left (min_le_left (2*(Column.f:ℝ)) (q.bond q.F U W))
    rate_constants.2.2.2
  linarith only [hd,h₁,h₂,hc]

theorem double_offset_total {B : q.BlockTrees} (hx : x ∈ subtourLP n) :
    (∑ V ∈ M.doubles, ∑ W ∈ q.isolates J, M.doubleFee V W) +
      (M.claims.card:ℝ)*(2*(eps:ℝ)-0.019071) ≤ B.completionCap J + q.bridgeCreditAt J := by
  have go (W) (hw : W ∈ q.isolates J) : ∃ U ∈ J ∩ q.ordinary,
      (∑ V ∈ M.doubles, M.doubleFee V W) + (if M.short W then 2*(eps:ℝ)-0.019071 else 0) ≤
        min 1 (q.bond q.F U W) + unitVa x W := by
    by_cases hs : M.short W
    · obtain ⟨U,h⟩ := M.pressured_of_claim hx (mem_filter.mpr ⟨hw,hs⟩)
      refine ⟨U,h.regular,?_⟩
      have hv := (h.short_bounds hx hs).1 U h.regular
      have hn := q.unitVa_nn_at hx (q.blocks.sub _ (mem_filter.mp M.path.g.rel.1).1
        (mem_sdiff.mp (mem_filter.mp hw).1).1)
      rw [ite_eq_left hs,min_eq_right (hv.le.trans (by norm_num))]
      exact h.double_offset.trans (le_add_of_nonneg_right hn)
    unfold short at hs
    push Not at hs
    obtain ⟨U,hu,h⟩ := hs
    have hn : 0 ≤ M.receipts W := sum_nonneg fun _ _ => solo_nn (q.bond_nn hx ..)
    rw [ite_eq_right (show ¬M.short W from fun hs => (hs _ hu).not_ge h),add_zero]
    exact ⟨U,hu,(le_add_of_nonneg_left hn).trans h⟩
  choose! p hp hh using go
  have h₁ := sum_le_sum hh
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_comm] at h₁
  refine h₁.trans (add_le_add (capped_stars hx M.path.g.rel.1 p hp Subset.rfl) ?_)
  rw [bridgeCreditAt,ite_eq_left (And.intro M.path.g.rel M.path.zero)]
  exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (q.terminal_sub J))
    fun _ hu _ => q.unitVa_nn_at hx (q.blocks.sub _ (mem_filter.mp M.path.g.rel.1).1 hu)

theorem capped_owner_rates {B : q.BlockTrees} (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.owners, M.rate U) + (M.claims.card:ℝ)*(2*(eps:ℝ)-0.019071) ≤
      ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) + B.completionCap J + q.bridgeCreditAt J +
      (M.singles.card:ℝ)*eps := by
  have h := sum_le_sum (s:=M.doubles) fun _ hu => M.double_bill hx hq hu
  rw [sum_add_distrib,← sum_mul] at h
  have hs := sum_le_sum (s:=M.singles) fun _ hu =>
    (mul_le_mul_of_nonneg_left (M.single_cap hx hq hu) tariff_values.2.1).trans_eq
      betaFacts.2.2.2.2.2.2.1
  rw [sum_const,nsmul_eq_mul] at hs
  have h₀ : (∑ U ∈ M.doubles, ((q.stake H T J U).card:ℝ)) + (M.singles.card:ℝ)
      ≤ (q.isolates J).card := by exact_mod_cast M.charge_count
  have he := mul_le_mul_of_nonneg_right h₀ betaFacts.2.2.2.2.2.2.2.1
  rw [← sum_sdiff M.single_sub,← doubles]
  unfold rate at *
  linarith only [h,hs,he,M.double_offset_total (B:=B) hx]

def chargedLeaves := min M.claims.card (M.singles.card/2)

theorem charged_limits (hx : x ∈ subtourLP n) :
    4*M.chargedLeaves ≤ (H \ q.trialEdges T J).card ∧
    3*M.chargedLeaves ≤ (q.isolates J).card := by
  have h := M.claims_le hx
  have lower := M.lower
  have parts := M.parts
  have count := M.count
  unfold chargedLeaves
  omega

theorem charged_round {s k : ℕ} {g : ℝ}
    (low : g ≤ (k:ℝ)*0.019071)
    (high : g + (k:ℝ)*(2*(eps:ℝ)-0.019071) ≤ (s:ℝ)*eps) :
    g ≤ (↑(min k (s/2)):ℝ)*0.019071 := by
  rcases le_or_gt k (s/2) with h|h
  · rw [min_eq_left h]
    exact low
  rw [min_eq_right h.le]
  have hk : (↑(s/2:ℕ):ℝ)+1 ≤ k := by exact_mod_cast h
  have hs : (s:ℝ) ≤ 2*(↑(s/2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : s ≤ 2*(s/2)+1)
  norm_num [eps] at high
  linarith only [hk,hs,high]

end MissBatch
namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
  (M : q.MissBatch (B.heavy J) (q.portion P.tree J) J)

theorem charged_price (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hm : (q.marked J).card = 0) :
    P.localGap A G J + qE*q.hardLoss J + Paths.Global.T*M.freeLoss ≤
      (M.chargedLeaves:ℝ)*0.019071 := by
  apply MissBatch.charged_round (P.amount_le A G M hx hq hs hsat hm)
  linarith only [P.actual_net A G M hx hq hs hsat hm,
    M.capped_owner_rates (B:=B) hx hq,M.free_nn hx]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.charged_price
#print axioms Reservations.Bands.Region.Schedule.MissBatch.charged_limits
