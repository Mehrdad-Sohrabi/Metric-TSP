import Reservations.PathTodayIncidence
import Reservations.PathTodayCycleCut

/-!
# §6.7. Charging the exchanged basis on the selected circuits only

No shared failed interior link is charged. The retained terminal ends
of the intact strings provide the entire incidence allowance, regardless
of the number of failures on bridge strings.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.HeavyDirections
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {J A : Finset (Piece n)}
  {H T F : Labels q.final.card} {e : Label q.final.card} {U V : Piece n}
  {D : q.HeavyDirections J H T} {E : q.HeavyDirections J F T}

def rimEnds (E : q.HeavyDirections J F T) (H : Labels q.final.card) (U : Piece n) :=
  (E.held U).filter fun V => (q.indexed (q.retainedRims H J)).Adj U V

theorem rimEnds_count (E : q.HeavyDirections J F T) (hf : F ⊆ q.heavyPool J)
    (hj : q.relevant J) (H : Labels q.final.card) :
    (∑ U ∈ J ∩ q.ordinary, ((E.rimEnds H U).card:ℝ)) ≤ 2*((q.unbroken H J).card:ℝ) := by
  have h := E.sum_held (fun U V => if (q.indexed (q.retainedRims H J)).Adj U V
    then (1:ℝ) else 0)
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  unfold rimEnds
  rw [h]
  refine le_trans ?_ (show ((q.retainedRims H J).card:ℝ) ≤ 2*((q.unbroken H J).card:ℝ) by
    exact_mod_cast q.retainedRims_bound hj H)
  refine Nat.cast_le.mpr (card_le_card (fun e he => ?_))
  obtain ⟨he,h⟩ := mem_filter.mp he
  exact (E.held_index hf he _).mp h

theorem Shift.charge_circuit (g : D.Shift E) {w r : ℝ} (hw : IncidenceRate w r)
    (C : q.CycleSet J) (hx : x ∈ subtourLP n) (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    w*(C.insideLoss + C.interiorFee) + r*(q.cycles J:ℝ) + r*((q.innerMiss H T J).card:ℝ) ≤
      qE*q.hardLoss J + (q.hardLoss J - E.used) + r*((q.denseEdges H T J).card:ℝ) := by
  have h₀ := sum_le_sum (s:=C.interior) fun U hu =>
    g.charge_end hw C hx hj h t hk (C.in_subset hu)
  have h₁ : (∑ U ∈ C.interior, ((E.sharedEnds H U).card:ℝ)) ≤
      2*((q.unbroken H J).card:ℝ) := by
    refine le_trans ?_ (E.rimEnds_count g.basis.sub hj H)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg C.in_subset
      (f:=fun U => ((E.rimEnds H U).card:ℝ)) (fun U _ _ => Nat.cast_nonneg _))
    refine sum_le_sum fun U hu => Nat.cast_le.mpr (card_le_card fun V hv => ?_)
    obtain ⟨hv,ha⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv,(q.indexed_union ha).resolve_right
      (C.no_inner_adj hj.1 h.1 t hk hu (E.held_sub U hv))⟩
  have h₂ : qE*C.insideLoss ≤ qE*q.hardLoss J := by
    rw [q.hard_eq hj]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg C.in_subset
      (fun U hu _ => q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2))) qe_nonneg
  have h₃ : (∑ U ∈ C.interior, (q.loss U - E.spent U)) ≤ q.hardLoss J - E.used := by
    rw [q.hard_eq hj,blockLosses,used,← sum_sub_distrib]
    exact sum_le_sum_of_subset_of_nonneg C.in_subset
      (fun U hu _ => sub_nonneg.mpr (E.spent_le_loss hx hj.1 hu))
  have h₄ : ((q.denseEdges H T J).card:ℝ) = (q.cycles J:ℝ) +
      2*((q.unbroken H J).card:ℝ) + (q.innerMiss H T J).card := by
    rw [q.unbroken_count hj h.1 t hk]
    exact_mod_cast dense_exact hj h t hk
  simp only [sum_add_distrib,← mul_sum,C.interior_fee_sum] at h₀
  rw [h₄]
  unfold CycleSet.insideLoss at h₂ ⊢
  linarith only [h₀,h₂,h₃,mul_le_mul_of_nonneg_left h₁ hw.rate_nn]

end Reservations.Bands.Region.Schedule.HeavyDirections
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.Shift.charge_circuit
