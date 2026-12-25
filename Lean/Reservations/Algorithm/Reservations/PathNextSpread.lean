import Reservations.PathNextFees

/-!
# §6.7. Paying all single owners at their actual destinations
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

namespace MissBatch
open Paths.Price (eps z₀ X₀)
variable (M : q.MissBatch H T J)

def singleFees (_M : q.MissBatch H T J) (U) := ∑ W ∈ q.isolates J, solo (q.bond q.F U W)

theorem singleFees_le (hx : x ∈ subtourLP n) (U) :
    min (eps:ℝ) ((Paths.Price.bp:ℝ)*q.isolateMass J U) ≤ M.singleFees U := by
  rw [isolateMass,mul_sum]
  exact clip_total (fun _ _ => mul_nonneg betaFacts.2.1 (q.bond_nn hx ..)) betaFacts.1

namespace Intervals
variable {M} (A : M.Intervals)

theorem spread (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ M.singles) :
    M.rate U ≤ ((Column.R:ℝ)-1) + (Paths.Price.bp:ℝ)*(∑ V ∈ A.inside U, q.loss V) +
      A.cost U + M.singleFees U := by
  have a := A.arrow hu
  have h₁ := a.face_bound (A.segment U hu) (A.outside U hu) hx
  have hl : 0 ≤ ∑ V ∈ A.inside U, q.loss V :=
    sum_nonneg fun _ h => q.loss_nn hx (q.ordinary_final (mem_inter.mp ((A.segment U hu).inside h)).2)
  have h₂ : 0 ≤ A.cost U := le_min betaFacts.1
    (mul_nonneg (by norm_num [Paths.Price.eps,Column.f]) (le_max_left _ _))
  have h₃ := M.singleFees_le hx U
  have h₄ := M.single_cap hx hq hu
  rcases le_total (eps:ℝ) ((Paths.Price.bp:ℝ)*q.isolateMass J U) with h|h
  · rw [min_eq_left h] at h₃
    obtain ⟨_,hb,_,_,_,_,he,_⟩ := betaFacts
    rw [rate]
    linarith only [h₂,h₃,he,mul_nonneg hb hl,mul_le_mul_of_nonneg_left h₄ tariff_values.2.1]
  rw [min_eq_right h] at h₃
  have h₅ : M.rate U ≤ ((Column.R:ℝ)-1) +
      (Paths.Price.bp:ℝ)*((∑ V ∈ A.inside U, q.loss V)+q.isolateMass J U) + A.cost U := by
    unfold rate cost tipDebit
    refine scaled (add_nonneg hl (isolateMass_nn hx)) h₄ ?_
    linarith only [h₁,A.payment U hu,surcharge_nn (x:=x) (M.tip (A.link U))]
  linarith only [h₃,h₅]

theorem coverage (hx : x ∈ subtourLP n) :
    (∑ U ∈ M.singles, ∑ V ∈ A.inside U, q.loss V) ≤ 2*M.freeLoss := by
  have eq (U) (hu : U ∈ M.singles) :
      (∑ V ∈ A.inside U, q.loss V) = ∑ V ∈ M.free, if V ∈ A.inside U then q.loss V else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (A.inside_free hu)]
  rw [sum_congr rfl eq,sum_comm,freeLoss,mul_sum]
  refine sum_le_sum fun V hv => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hp : ((A.passing V).card:ℝ) ≤ 2 := by exact_mod_cast A.passing_le V
  exact mul_le_mul_of_nonneg_right hp
    (q.loss_nn hx (q.ordinary_final (mem_inter.mp (mem_sdiff.mp hv).1).2))

end Intervals

theorem single_bill (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.singles, M.rate U) ≤
      (M.singles.card:ℝ)*((Column.R:ℝ)-1) + M.freeLoss + q.bridgeCreditAt J +
      ∑ U ∈ M.singles, M.singleFees U := by
  obtain ⟨A⟩ := M.has_intervals
  have h := sum_le_sum (s:=M.singles) fun _ hu => A.spread hx hq hu
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
  have hh := mul_le_mul_of_nonneg_left (A.coverage hx) betaFacts.2.1
  have hb : 2*(Paths.Price.bp:ℝ) ≤ 1 := by linarith only [betaFacts.2.1,betaFacts.2.2.1]
  linarith only [h,hh,A.far_total hx,mul_le_mul_of_nonneg_right hb (M.free_nn hx)]

end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.single_bill
