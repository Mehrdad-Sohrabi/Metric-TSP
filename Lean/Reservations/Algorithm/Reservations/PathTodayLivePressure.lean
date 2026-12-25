import Reservations.PathTodayLiveCharge

/-!
# §6.7. Rank and payment for the actual circuit strings

Both comparisons use the same optimal covering tree. One charges
intact strings of the selected circuit, the other charges intact strings
in components with at least three terminals. Taking the smaller count
tightens both inequalities. The rank deductions always use the number
of intact circuit strings alone.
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

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)


variable {w r : ℝ}

def liveCount (B : q.BlockTrees) (J) := ((q.circuit J).liveStrings (B.heavy J)).card

def chargedCount (B : q.BlockTrees) (J) :=
  min (liveCount B J) (q.largeStrings (B.heavy J) J).card

def liveCredit (B : q.BlockTrees) (J) (w r : ℝ) :=
  w*(q.circuit J).pressure - max (w-Paths.Price.w₀) 0*q.endFee J -
    r*(2*(chargedCount B J:ℝ))

theorem live_funding (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (ht : 3 ≤ (q.terminals J).card)
    (hw : HeavyDirections.IncidenceRate w r) (hle : w ≤ wi) :
    P.blockNet A G J + B.completionCap J + q.directBudget J + liveCredit B J w r ≤
      q.pressureCredit J + 0.209*(P.failures J:ℝ) + q.allMarks J -
      0.160*((q.isolates J).card:ℝ) - 1.160*(q.spare (B.heavy J) J:ℝ) -
      1.204*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) := by
  rcases le_total (q.largeStrings (B.heavy J) J).card (liveCount B J) with hm|hm
  · rw [liveCredit,chargedCount,min_eq_right hm]
    exact P.class_funding A G hx hq hs hsat hj ht hw hle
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
  have h₀ := g.charge_live hw (q.circuit J) hx hj h t keeps
  have h₁ := mul_le_mul_of_nonneg_left (exposure_inside hx hq hj.1) hw.weight_nn
  have h₂ := q.weight_le_credit J hw.weight_nn hle
  have he : B.optimize.choose.prescribedLoss J + liveCredit B J w r ≤
      (A.blockBill G J).shared + q.blockLosses J + q.hardLoss J + q.overcharge J -
      (A.blockBill G J).dPlus + (Column.f:ℝ)*(P.failures J:ℝ) +
      q.pressureCredit J + qE*q.hardLoss J := by
    rw [RegionalDirections.blockBill,dite_eq_left hj.1,liveCredit,chargedCount,min_eq_left hm,liveCount]
    dsimp only [b] at hd
    linarith only [h₀,h₁,h₂,hd]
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
  have hh := P.blockNet_bound A G (J:=J)
  rw [B.active_net hj.1 hj.2.1,q.rank_decomposition (B.heavy J) hj] at hh
  have hv := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (P.failures J))
  unfold untestedRate at hv
  unfold allMarks markValue
  linarith only [he,hh,hv,mul_le_mul_of_nonneg_left h₀ hT,
    mul_le_mul_of_nonneg_left hd tariff_values.1,
    mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) (q.isolates J).card),
    mul_le_mul_of_nonneg_right hp h₁,mul_le_mul_of_nonneg_right hk h₂]

theorem live_ledger (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (ht : 3 ≤ (q.terminals J).card)
    (hw : HeavyDirections.IncidenceRate w r) (hle : w ≤ wi) :
    P.blockNet A G J + q.directBudget J + liveCredit B J w r +
      0.063*((q.marked J).card:ℝ) ≤ q.pressureCredit J + 0.209*(P.failures J:ℝ) +
      0.428*residualMarks B J - 0.160*((q.isolates J).card:ℝ) -
      1.160*(q.spare (B.heavy J) J:ℝ) -
      1.204*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) := by
  linarith only [P.live_funding A G hx hq hs hsat hj ht hw hle,
    linear_capped_marks (B:=B) hx hq hj,mark_cost_le hx hq hj.1,
    mul_le_mul_of_nonneg_right tariff_values.2.2.2.1
      (Nat.cast_nonneg (α:=ℝ) (q.marked J).card)]

include P in
theorem live_rate (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J) :
    0.489*(q.cycles J:ℝ) - 0.158*(liveCount B J:ℝ) ≤
      wi*(q.circuit J).pressure - (wi - Paths.Price.w₀)*q.endFee J := by
  have h := P.order.priority hx hq J (mem_filter.mp hj.1).1
  obtain ⟨hw,_,_,_,hz,hs,hr⟩ := dense_rates
  have hp := mul_le_mul_of_nonneg_left ((q.circuit J).live_pressure hj h) hw
  have h₂ : ((q.activeEnds J).card:ℝ) ≤ 2*(liveCount B J:ℝ) := by
    exact_mod_cast (q.circuit J).live_two hj h
  have hL := Nat.cast_nonneg (α:=ℝ) (liveCount B J)
  have h₃ := mul_le_mul_of_nonneg_right hs
    (add_nonneg hL (Nat.cast_nonneg (α:=ℝ) (q.cycles J)))
  rw [endFee]
  unfold liveCount at *
  linarith only [hp,h₂,h₃,hL,
    mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α:=ℝ) (q.cycles J)),
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) (q.activeEnds J).card)]

theorem live_high (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (ht : 3 ≤ (q.terminals J).card) :
    P.blockNet A G J + q.directBudget J + 0.489*(q.cycles J:ℝ) +
      0.063*((q.marked J).card:ℝ) ≤ q.pressureCredit J +
      0.334*(chargedCount B J:ℝ) + 0.158*(liveCount B J:ℝ) +
      0.209*(P.failures J:ℝ) + 0.428*residualMarks B J - 0.160*((q.isolates J).card:ℝ) -
      1.160*(q.spare (B.heavy J) J:ℝ) -
      1.204*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) := by
  have hh := P.live_ledger A G hx hq hs hsat hj ht HeavyDirections.heavyRate le_rfl
  rw [liveCredit,max_eq_left (sub_nonneg.mpr weight_limits.2.1)] at hh
  linarith only [hh,P.live_rate hx hq hj]

theorem live_middle (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (ht : 3 ≤ (q.terminals J).card) :
    P.blockNet A G J + q.directBudget J + 0.218*(q.cycles J:ℝ) +
      0.063*((q.marked J).card:ℝ) ≤ q.pressureCredit J +
      0.096*(chargedCount B J:ℝ) + 0.044*(liveCount B J:ℝ) +
      0.209*(P.failures J:ℝ) + 0.428*residualMarks B J - 0.160*((q.isolates J).card:ℝ) -
      1.160*(q.spare (B.heavy J) J:ℝ) -
      1.204*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) := by
  have rates : qE ≤ (Paths.Price.w₀:ℝ) ∧ 0.262 ≤ 2*qE ∧
      qE*(2*(Column.f:ℝ)) ≤ 0.044 := by
    norm_num [Paths.Price.w₀,Column.k,Column.f,Column.ded,qE,Paths.Price.qE,Paths.Price.τ,
      Column.cQ,Column.zeta,Column.mu,Column.rho,Column.v,Column.B,Column.h,Column.fH,
      Column.theta,Column.R]
  have hh := P.live_ledger A G hx hq hs hsat hj ht HeavyDirections.middleRate
    (rates.1.trans weight_limits.2.1)
  rw [liveCredit,max_eq_right (sub_nonpos.mpr rates.1),zero_mul,sub_zero] at hh
  have h := P.order.priority hx hq J (mem_filter.mp hj.1).1
  have hp := mul_le_mul_of_nonneg_left ((q.circuit J).live_pressure hj h)
    HeavyDirections.middleRate.weight_nn
  unfold liveCount
  linarith only [hh,hp,
    mul_le_mul_of_nonneg_right rates.2.1 (Nat.cast_nonneg (α:=ℝ) (q.cycles J)),
    mul_le_mul_of_nonneg_right rates.2.2
      (add_nonneg (Nat.cast_nonneg (α:=ℝ) ((q.circuit J).liveStrings (B.heavy J)).card)
        (Nat.cast_nonneg (α:=ℝ) (q.cycles J)))]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.live_high
#print axioms Reservations.Bands.Region.Schedule.PriceRun.live_middle
