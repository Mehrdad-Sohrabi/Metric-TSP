import Reservations.PathTodayCycleCharge

/-!
# §6.7. Pressure credit without paying for the skipped ends twice

All premiums and witness bills refer to the original path tree. The
alternative heavy basis is a competitor only for the optimized covering
tree, so the proof does not change the algorithm or its tie-breaking.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4400000
set_option maxRecDepth 8200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H T F : Labels q.final.card} {D : q.HeavyDirections J H T}
  {E : q.HeavyDirections J F T} {S : q.PriceSeed} {B : q.BlockTrees}

namespace HeavyDirections
theorem Shift.reprice (g : D.Shift E) (G : Edges n) (M : Finset (Piece n))
    (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (h : q.First H J) (hs : D.Saturated) :
    (∑ e ∈ F, (1-q.cap e)) ≤ (∑ U ∈ J ∩ q.ordinary, D.testCharge G U) +
      q.blockLosses J + E.used + q.overcharge J -
      (∑ U ∈ J ∩ q.ordinary, D.bypassShare G M U) +
      (Column.f:ℝ)*((H \ q.trialEdges T J).card:ℝ) := by
  have hr : (∑ U ∈ J ∩ q.ordinary, ((E.untested U).card:ℝ)) ≤
      ((H \ q.trialEdges T J).card:ℝ) := by
    have he := E.count_assigned
    rw [← h.1.equal_card g.basis (inter_subset_right.trans
      ((q.block_sub J).trans q.F_sub))] at he
    simp only [g.same] at he
    linarith only [he,D.count_assigned,D.missed hs]
  have he (U) : E.testCharge G U = D.testCharge G U := by
    simp only [testCharge,weight,blockedCount,testSlot,g.same]
  have hb (U) : E.bypassShare G M U = D.bypassShare G M U := by
    simp only [bypassShare,g.same]
  have debit (U) (hu : U ∈ J ∩ q.ordinary) :
      testMass x U (E.held U) ≤ D.testCharge G U + q.loss U + E.spent U + q.extra U -
        D.bypassShare G M U + (Column.f:ℝ)*(E.untested U).card := by
    rw [← he,← hb]
    linarith only [E.held_consumption (fun _ => ∅) (fun _ => ∅) G M hx hq hj.1 hu,
      E.per_untested (fun _ => ∅) (fun _ => ∅) hx hq hj.1 hu]
  have hd := sum_le_sum debit
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at hd
  rw [E.deficit_eq,blockLosses,overcharge,used]
  linarith only [hd,mul_le_mul_of_nonneg_left hr
    (show (0:ℝ) ≤ Column.f from Incidence.paperPolicy.nonneg)]
end HeavyDirections

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)


variable {w r : ℝ}

def shiftedCredit (J : Finset (Piece n)) (w r : ℝ) :=
  w*(q.circuit J).pressure - max (w-Paths.Price.w₀) 0 * q.endFee J +
    r*(q.cycles J:ℝ) + r*(P.innerFailures J:ℝ) - r*(P.dense J:ℝ)

theorem shifted_refund (hx : x ∈ subtourLP n) (hq : q.Full) (hsat : A.Saturated)
    (hj : q.relevant J) (hw : HeavyDirections.IncidenceRate w r) (hle : w ≤ wi) :
    P.shiftedCredit J w r +
      (A.blockBill G J).beyond + 2*(Column.f:ℝ)*q.skipSlots (B.heavy J) J ≤
      q.pressureCredit J + qE*q.hardLoss J + A.unused G J + B.refund J +
        (Column.f:ℝ)*(P.failures J:ℝ) := by
  let b := A.blocks J hj.1
  have hb := (mem_filter.mp hj.1).1
  have h := P.order.priority hx hq J hb
  have t := q.portion_forest A.tree hb
  have keeps := B.fixed_on A.extendsFixed hb
  obtain ⟨F,E,g⟩ := b.dirs.shift_exists hj h t keeps (hsat J hj.1)
  have locked : B.locked J ⊆ F :=
    inter_subset_right.trans (q.pinned_inside hj h g.preserve)
  have hd := (B.optimize.choose_spec.exchanged hb g.basis locked).trans
    (g.reprice G b.bypass hx hq hj h (hsat J hj.1))
  rw [← b.shared_total G hx hj.1] at hd
  change B.optimize.choose.prescribedLoss J ≤ (b.bill G).shared + q.blockLosses J +
    E.used + q.overcharge J - (b.bill G).dPlus + (Column.f:ℝ)*(P.failures J:ℝ) at hd
  have h₀ := g.charge_circuit hw (q.circuit J) hx hj h t keeps
  have h₁ := mul_le_mul_of_nonneg_left (exposure_inside hx hq hj.1) hw.weight_nn
  have h₂ := q.weight_le_credit J hw.weight_nn hle
  rw [RegionalDirections.unused,RegionalDirections.blockBill,dite_eq_left hj.1,
    BlockTrees.refund,TestBill.net,shiftedCredit,dense,innerFailures]
  dsimp only [b] at hd
  linarith only [h₀,h₁,h₂,hd]

theorem shifted_net (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J)
    (hw : HeavyDirections.IncidenceRate w r) (hle : w ≤ wi) :
    P.blockNet A G J + B.completionCap J + q.directBudget J + P.shiftedCredit J w r ≤
      q.pressureCredit J + 0.209*(P.failures J:ℝ) + q.allMarks J -
      0.160*((q.isolates J).card:ℝ) - 1.160*(q.spare (B.heavy J) J:ℝ) -
      1.204*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) := by
  have hb := (mem_filter.mp hj.1).1
  have hd : ((P.discounted J).card:ℝ) + 1 ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) :=
    by exact_mod_cast P.discount_count hs hj.1 hj.2.1
  have h₁ : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast (q.spare_nn hj.1 (B.basis J hb) (q.relevant_two hj))
  have h₂ : 0 ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast q.classes_positive hj.2.1 (B.heavy J))
  have hf : (0:ℝ) ≤ Column.f := Incidence.paperPolicy.nonneg
  have h₀ : (A.blockBill G J).beyond ≤ (Column.f:ℝ)*(P.failures J:ℝ) := by
    rw [RegionalDirections.blockBill,dite_eq_left hj.1,failures]
    refine le_trans (le_add_of_nonneg_right ?_)
      ((A.blocks J hj.1).not_tried hx hq hj.1 (hsat J hj.1) G)
    exact mul_nonneg hf (Nat.cast_nonneg _)
  have hT : 0 ≤ Paths.Global.T := by
    norm_num [Paths.Global.T,Paths.Price.T,Column.rho,Column.v,Column.zeta,Column.mu]
  obtain ⟨hu,hp,hk,_⟩ := missed_rates
  have hh := P.shifted_refund A G hx hq hsat hj hw hle
  have hv := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (P.failures J))
  unfold untestedRate at hv
  rw [blockNet]
  refine le_trans (add_le_add (add_le_add (add_le_add
    (sub_le_sub (sub_le_sub (min_le_left _ _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) ?_
  rw [openCost,gross,B.active_net hj.1 hj.2.1,credits,q.rank_decomposition (B.heavy J) hj]
  unfold allMarks markValue
  linarith only [hh,hv,mul_le_mul_of_nonneg_left h₀ hT,
    mul_le_mul_of_nonneg_left hd tariff_values.1,
    mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) (q.isolates J).card),
    mul_le_mul_of_nonneg_right hp h₁,mul_le_mul_of_nonneg_right hk h₂]

theorem shifted_ledger (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J)
    (hw : HeavyDirections.IncidenceRate w r) (hle : w ≤ wi) :
    P.blockNet A G J + q.directBudget J + P.shiftedCredit J w r +
      0.063*((q.marked J).card:ℝ) ≤ q.pressureCredit J + 0.209*(P.failures J:ℝ) +
      0.428*residualMarks B J - 0.160*((q.isolates J).card:ℝ) -
      1.160*(q.spare (B.heavy J) J:ℝ) -
      1.204*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) := by
  linarith only [P.shifted_net A G hx hq hs hsat hj hw hle,
    linear_capped_marks (B:=B) hx hq hj,mark_cost_le hx hq hj.1,
    mul_le_mul_of_nonneg_right tariff_values.2.2.2.1
      (Nat.cast_nonneg (α:=ℝ) (q.marked J).card)]

theorem shifted_funding (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) :
    P.blockNet A G J + q.directBudget J + 0.656*(q.cycles J:ℝ) + 0.167*(P.innerFailures J:ℝ) +
      0.063*((q.marked J).card:ℝ) ≤ q.pressureCredit J + 0.167*(P.dense J:ℝ) +
      0.209*(P.failures J:ℝ) + 0.428*residualMarks B J - 0.160*((q.isolates J).card:ℝ) -
      1.032*(q.spare (B.heavy J) J:ℝ) -
      1.046*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) + 0.158 := by
  have hh := P.shifted_ledger A G hx hq hs hsat hj HeavyDirections.heavyRate le_rfl
  rw [shiftedCredit,max_eq_left (sub_nonneg.mpr weight_limits.2.1)] at hh
  linarith only [hh,heavy_rate_pressure B hj]

theorem middle_funding (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) :
    P.blockNet A G J + q.directBudget J + 0.266*(q.cycles J:ℝ) + 0.048*(P.innerFailures J:ℝ) +
      0.063*((q.marked J).card:ℝ) ≤ q.pressureCredit J + 0.048*(P.dense J:ℝ) +
      0.209*(P.failures J:ℝ) + 0.428*residualMarks B J - 0.160*((q.isolates J).card:ℝ) -
      1.160*(q.spare (B.heavy J) J:ℝ) -
      1.204*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      0.044*((q.spare (B.heavy J) J:ℝ) + (q.heavyClasses (B.heavy J) J).card) := by
  have rates : qE ≤ (Paths.Price.w₀:ℝ) ∧ 0.262 ≤ 2*qE ∧
      qE*(2*(Column.f:ℝ)) ≤ 0.044 := by
    norm_num [Paths.Price.w₀,Column.k,Column.f,Column.ded,qE,Paths.Price.qE,Paths.Price.τ,
      Column.cQ,Column.zeta,Column.mu,Column.rho,Column.v,Column.B,Column.h,Column.fH,
      Column.theta,Column.R]
  have hh := P.shifted_ledger A G hx hq hs hsat hj HeavyDirections.middleRate
    (rates.1.trans weight_limits.2.1)
  rw [shiftedCredit,max_eq_right (sub_nonpos.mpr rates.1),zero_mul,sub_zero] at hh
  have hb := (mem_filter.mp hj.1).1
  have hf := B.basis J hb
  have he := B.best J hb
  have h₁ : (((B.tree J \ B.heavy J).card:ℝ) + (q.strings J).card) + 1 =
      (q.terminals J).card + (q.cycles J:ℝ) := by
    exact_mod_cast q.rank_excess hj hf he.toForest he.keeps
  have h₂ : (((B.tree J \ B.heavy J).card:ℝ) + 1) =
      (q.heavyClasses (B.heavy J) J).card + ((q.isolates J).card:ℝ) := by
    exact_mod_cast q.completion_count hj.1 hf he.toForest he.keeps
  have hs₀ := mul_le_mul_of_nonneg_left ((q.circuit J).pressure_strings hj)
    HeavyDirections.middleRate.weight_nn
  unfold spare at hh ⊢
  push_cast at hh ⊢
  linarith only [hh,h₁,h₂,hs₀,
    mul_le_mul_of_nonneg_right rates.2.1 (Nat.cast_nonneg (α:=ℝ) (q.cycles J)),
    mul_le_mul_of_nonneg_right rates.2.2 (Nat.cast_nonneg (α:=ℝ) (q.strings J).card)]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.shifted_funding
#print axioms Reservations.Bands.Region.Schedule.PriceRun.middle_funding
