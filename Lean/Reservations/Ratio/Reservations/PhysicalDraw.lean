import Reservations.RegionalFamily
import Reservations.TailCredit
import Reservations.LotteryScores
import Reservations.RegionalChoice

/-!
# The alternate draw before the exterior sample is revealed

The scalar benchmark uses prices divided by the level price. Both the
probabilities and the normalizations here are functions of the original
LP and the internal tree. In particular they are defined before the
candidate is known to be a singleton.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
variable {n : ℕ} {c x : Vec n} {Q U : Shore n} {s : ℝ}

theorem lam_nn : 0 ≤ Λ := by norm_num [Λ]
theorem grid_nn : 0 ≤ ρ := by norm_num [ρ]

def fractionPaid (s y : ℝ) := (units s ρ y:ℝ)*tick s ρ/s
def crossingPremium (s y : ℝ) := (y-s)/s

def physicalDraw (c : Vec n) (hx : x ∈ subtourLP n) (hs : 0 < s) (Q U : Shore n) :
    Score.Draw ↥(inner Q U) ρ where
  p e := alternateWeight x Λ Q U (intervalLabels c s ρ) e.val
  t e := crossingPremium s (c e.val)
  a e := fractionPaid s (c e.val)
  positive e := (alternateWeight_bounds _ hx lam_nn Q U _).1
  atMost := (alternateWeight_total _ hx lam_nn Q U).trans_le (min_le_left _ _)
  rounded e := by have h := grid_nn; unfold fractionPaid tick; positivity
  legal := by
    intro i hi
    have h : i.val ∈ intervalLabels c s ρ := by
      by_contra hh
      simp [alternateWeight,hh] at hi
    obtain ⟨a,b⟩ := (mem_filter.mp h).2
    have hh : c i.val-s ≤ s*ρ := by linarith
    have he := (rounding hs.le grid_nn a).2.2
    rw [min_eq_right hh] at he
    unfold crossingPremium fractionPaid
    refine ⟨div_nonneg (sub_nonneg.mpr a) hs.le,
      (div_le_iff₀ hs).mpr (by linarith),?_⟩
    rw [div_le_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne']
    unfold tick at *
    linarith only [he]

def increaseCap (c : Vec n) (s : ℝ) (J : Finset (Edge n)) :=
  min (∑ e ∈ J, (c e-s)) (s*ρ)

def premiumSum (c : Vec n) (s : ℝ) (J : Finset (Edge n)) :=
  ∑ e ∈ J, (units s ρ (c e):ℝ)*tick s ρ

def selectedPremium (c : Vec n) (s : ℝ) (J : Finset (Edge n)) :=
  if J.card = 1 then increaseCap c s J/s else premiumSum c s J/s

theorem premium_bounds (hs : 0 < s) (J : Finset (Edge n)) (hc : ∀ e ∈ J, s ≤ c e) :
    0 ≤ selectedPremium c s J ∧ (J.card = 1 → selectedPremium c s J ≤ ρ) ∧
      (∑ e ∈ J, fractionPaid s (c e)) ≤ selectedPremium c s J := by
  have hr := grid_nn
  have hu : 0 ≤ ∑ e ∈ J, fractionPaid s (c e) :=
    sum_nonneg fun _ _ => by unfold fractionPaid tick; positivity
  have hl : (∑ e ∈ J, fractionPaid s (c e)) ≤ selectedPremium c s J := by
    unfold selectedPremium fractionPaid
    rw [← sum_div]
    split
    · rename_i h
      apply div_le_div_of_nonneg_right _ hs.le
      obtain ⟨e,he⟩ := card_eq_one.mp h
      rw [he,increaseCap,sum_singleton,sum_singleton,min_comm]
      exact (rounding hs.le hr (hc _ (he.symm ▸ mem_singleton_self _))).2.1
    · exact le_rfl
  refine ⟨hu.trans hl,?_,hl⟩
  intro h
  rw [selectedPremium,ite_eq_left h,div_le_iff₀ hs,mul_comm ρ]
  exact min_le_right _ _

theorem physical_bonus (c : Vec n) (hx : x ∈ subtourLP n) (hs : 0 < s)
    (Q U : Shore n) (w : ℝ) :
    (alternateLaw (intervalLabels c s ρ) hx lam_nn Q U).avg
      (fun z => match z with
        | none => (0:ℝ)
        | some i => max 0 (s*w-(c i.val-s))) =
      s*(physicalDraw c hx hs Q U).bonus w := by
  rw [Law.avg,Fintype.sum_option]
  simp only [mul_zero,zero_add,Score.Draw.bonus,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change alternateWeight x Λ Q U _ i.val * max 0 (s*w-(c i.val-s)) =
    s*(alternateWeight x Λ Q U _ i.val*max 0 (w-((c i.val-s)/s)))
  rw [mul_left_comm s (alternateWeight _ _ _ _ _ _),mul_max_of_nonneg _ _ hs.le,
    mul_zero,mul_sub,mul_div_cancel₀ _ hs.ne']

theorem physical_A (c : Vec n) (hx : x ∈ subtourLP n) (hs : 0 < s)
    (Q U : Shore n) (W : Finset (Edge n)) :
    let J := inner Q U ∩ W
    let k := deficit W (Q \ U)
    let w := Panel.weight x Q U
    internalA hx lam_nn c s ρ Q U W =
      s*(physicalDraw c hx hs Q U).A w (selectedPremium c s J) J.card k := by
  intro J k w
  let q := alternateLaw (intervalLabels c s ρ) hx lam_nn Q U
  dsimp only [internalA,Score.Draw.A]
  by_cases h : J.card = 1
  · let cap := increaseCap c s J
    have hw : s*w+cap = s*(w+selectedPremium c s J) := by
      rw [selectedPremium,ite_eq_left h,mul_add,mul_div_cancel₀ _ hs.ne']
    have hh : (inner Q U ∩ W).card = 1 := h
    simp only [hh,h,ite_true]
    change q.avg (fun outcome => (s+cap)*w + match outcome with
      | none => 0 | some i => max 0 (s*w+cap-(c i.val-s))) = _
    rw [hw,q.avg_add (fun _ => (s+cap)*w),q.avg_const _]
    rw [physical_bonus c hx hs Q U]
    rw [mul_add s,selectedPremium,ite_eq_left h]
    unfold cap
    field_simp
  · have hh : (inner Q U ∩ W).card ≠ 1 := h
    simp only [hh,h,ite_false,Law.avg_const]
    rw [mul_max_of_nonneg _ _ hs.le,mul_zero]
    congr 1
    change 2*s*w-4*s*ρ*k+2*premiumSum c s J = _
    rw [selectedPremium,ite_eq_right h]
    field_simp

theorem physical_B (c : Vec n) (hx : x ∈ subtourLP n) (hs : 0 < s)
    (Q U : Shore n) (W : Finset (Edge n)) :
    let J := inner Q U ∩ W
    let k := deficit W (Q \ U)
    let w := Panel.weight x Q U
    internalB hx lam_nn c s ρ Q U W =
      s*(physicalDraw c hx hs Q U).B w (selectedPremium c s J) J.card k := by
  intro J k w
  dsimp only [internalB,Score.Draw.B]
  by_cases h : J.card = 1
  · have hh : (inner Q U ∩ W).card = 1 := h
    simp only [hh,h,ite_true,Law.avg_const,selectedPremium]
    change (s+increaseCap c s J)*w = _
    field_simp
  · have hh : (inner Q U ∩ W).card ≠ 1 := h
    simp only [hh,h,ite_false]
    rw [← physical_bonus c hx hs Q U,
      show s*(w-4*ρ*k) = s*w-4*s*ρ*k by ring]
    rfl

end Reservations.Exterior.Controls.Region
