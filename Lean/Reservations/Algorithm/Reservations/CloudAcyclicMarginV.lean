import Reservations.CloudAcyclicRatesV
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The unused local allowance and the active spoke credit for a high-rate
member, including the omission price for several components. -/
noncomputable section
namespace Reservations.Assembly.Mate
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Grid Bands.Schedules Laminar Column
open Bands.Region.Schedule Discount Incidence
set_option maxHeartbeats 2200000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {rx : RationalData x} {C : ChildTrees D} {i : Fin L.m} {g : ℝ}

theorem low_delta (hi : highSingle L i) (hl : highLower L rx i = true) :
    highImprovement L rx i ≤ 0.170 ∧
    highImprovement L rx i ≤ 0.170 - 0.2*(L.excess i-2) ∧
    (0.260 ≤ (L.trial i).z → highImprovement L rx i ≤ 0) := by
  rw [highImprovement,Sites.improvement,ite_eq_left hl]
  simp only [Sites.posPart,Rat.cast_sub,Rat.cast_max,Rat.cast_zero,Rat.cast_mul,
    show ((0.170:ℚ):ℝ) = 0.170 by norm_num,show ((0.4:ℚ):ℝ) = 0.4 by norm_num,
    show ((0.2:ℚ):ℝ) = 0.2 by norm_num,show ((12:ℚ):ℝ) = 12 by norm_num,
    show ((2:ℚ):ℝ) = 2 by norm_num,exactTotal_cast,exactRate_cast,show Sites.fH = fH from rfl]
  have f : (fH:ℝ) ≤ 0.2455 := by norm_num [Column.fH]
  have h1 := le_max_left (0:ℝ) (2-L.excess i)
  have h2 := le_max_left (0:ℝ) (L.excess i-2)
  have h3 := le_max_right (0:ℝ) (L.excess i-2)
  refine ⟨?_,?_,fun h => ?_⟩ <;> linarith [hi.1]

theorem upper_delta (hl : highLower L rx i = false) :
    highImprovement L rx i ≤ 0.91 - 40*(0.634-(L.trial i).z) ∧
    highImprovement L rx i ≤ 0.91 - 14*((L.trial i).z-0.635) := by
  let z := exactRate L rx i
  let E := exactSmall L rx i + exactLarge L rx i
  have h₁ := le_max_left (0:ℚ) (Sites.zc-z)
  have h₂ := le_max_right (0:ℚ) (z-Sites.zc)
  have h₃ := mul_nonneg (by decide +kernel : 0 ≤ Sites.lam)
    (le_max_left (0:ℚ) (Sites.E₀ z-E))
  have h₄ : Sites.zc ≤ 0.635 := by decide +kernel
  have h₅ : 0.634 ≤ Sites.zc := by decide +kernel
  have h₆ := le_max_right (0:ℚ) (Sites.zc-z)
  have h₇ := le_max_left (0:ℚ) (z-Sites.zc)
  have h : Sites.improvement false z E ≤ 0.91-40*(0.634-z) ∧
      Sites.improvement false z E ≤ 0.91-14*(z-0.635) := by
    simp only [Sites.improvement,Bool.false_eq_true,ite_false,Sites.tent,Sites.posPart]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]
  rw [highImprovement,hl]
  have he : (z:ℝ) = (L.trial i).z := exactRate_cast L rx i
  rw [← he]
  have a := sc_le h.1
  have b := sc_le h.2
  norm_num at a b ⊢
  exact ⟨a,b⟩

theorem inactive_delta (hi : highSingle L i) (hl : highLower L rx i = false)
    (off : i ∉ activeSpokes L rx) :
    highImprovement L rx i ≤ 0 := by
  by_cases h : 0.61 ≤ (L.trial i).z ∧ (L.trial i).z ≤ 0.70
  · have hp : spokeSaving L rx i ≤ 0 :=
      le_of_not_gt fun p => off (mem_filter.mpr ⟨mem_univ _,hi,h.1,h.2,p⟩)
    rw [spokeSaving_eq] at hp
    exact (line_estimate L rx i h.1).trans hp
  obtain ⟨a,b⟩ := upper_delta hl
  rcases not_and_or.mp h with h|h <;> linarith only [a,b,h]

theorem penalty_nn (L : D.Schedules hx) (i : Fin L.m) : 0 ≤ penalty L i := by
  rw [penalty]
  split
  next h =>
    have hn : 2 ≤ ((L.step i).increase (L.site i):ℝ) := by exact_mod_cast h
    exact add_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hn)
      (by linarith only [rates.2.2.2.1]))
  exact le_rfl

theorem limit_nn (L : D.Schedules hx) (i : Fin L.m) : 0 ≤ largeLimit L i :=
  add_nonneg (mul_nonneg (by linarith only [rates.1]) paperPolicy.theta_nn)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (rate_ceiling L i)))

theorem charge (full : (L.localPlan (L.site i)).Full) (hi : highSingle L i) (rx : RationalData x) :
    0 ≤ spokeCharge L rx i + penalty L i := by
  rw [spokeCharge,penalty]
  split
  · have hh := sc_le (by decide +kernel : Sites.omittedCost ≤ 275/1000)
    push_cast at hh
    linarith only [hh]
  split <;> first | exact add_nonneg (le_min (highUnused_nn L rx i hi full) (limit_nn L i)) le_rfl
                   | norm_num

theorem lower_off (hl : highLower L rx i = true) : i ∉ activeSpokes L rx :=
  fun h => Bool.false_ne_true ((lower_false L rx i (mem_filter.mp h).2.2.1).symm.trans hl)

theorem lower_margin (hl : highLower L rx i = true) :
    allowance L rx i = highUnused L rx i - highImprovement L rx i := by
  simp [allowance,lower_off hl]

theorem margin (full : (L.localPlan (L.site i)).Full) (hi : highSingle L i) (rx : RationalData x) :
    -0.170 ≤ allowance L rx i + penalty L i ∧
    (0.260 ≤ (L.trial i).z → 0 ≤ allowance L rx i + penalty L i) := by
  have hu := highUnused_nn L rx i hi full
  by_cases on : i ∈ activeSpokes L rx
  · have h := charge full hi rx
    rw [allowance,ite_eq_left on]
    split <;> constructor <;> first | linarith only [h,hu] | intro;linarith only [h,hu]
  rw [allowance,ite_eq_right on,ite_eq_right (fun h => on h.1)]
  have hp := penalty_nn L i
  cases hl : highLower L rx i with
  | false =>
    have hh := inactive_delta hi hl on
    exact ⟨by linarith only [hh,hu,hp],fun _ => by linarith only [hh,hu,hp]⟩
  | true =>
    obtain ⟨a,_,b⟩ := low_delta hi hl
    exact ⟨by linarith only [a,hu,hp],fun h => by linarith only [b h,hu,hp]⟩

theorem early_margin (full : (L.localPlan (L.site i)).Full) (hi : highSingle L i)
    (hl : highLower L rx i = false) (hz : (L.trial i).z ≤ 0.6) :
    0.4 ≤ allowance L rx i + penalty L i := by
  have off : i ∉ activeSpokes L rx := fun h => by linarith only [hz,(mem_filter.mp h).2.2.1]
  rw [allowance,ite_eq_right off,ite_eq_right (fun h => off h.1)]
  linarith only [hz,(upper_delta hl).1,highUnused_nn L rx i hi full,penalty_nn L i]

theorem main_margin (full : (L.localPlan (L.site i)).Full) (hi : highSingle L i)
    (pri : (L.step i).increase (L.site i) = 0) (hl : highLower L rx i = false) :
    0.8 * highUnused L rx i ≤ allowance L rx i := by
  rw [allowance]
  have hu := highUnused_nn L rx i hi full
  by_cases on : i ∈ activeSpokes L rx
  · rw [ite_eq_left on,ite_eq_left ⟨on,pri⟩]
    have h := charge full hi rx
    simp only [penalty,pri,show ¬2 ≤ (0:ℕ) by decide,ite_false] at h
    linarith only [h]
  rw [ite_eq_right on,ite_eq_right (fun h => on h.1)]
  linarith only [hu,inactive_delta hi hl on]

end Reservations.Assembly.Mate
