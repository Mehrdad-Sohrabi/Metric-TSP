import Reservations.SiteOrdinaryPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The remaining high-site head and contact demands (§12)

At an assigned small member, use the ordinary full table at u₀. The cost
of raising this target in the first upper row is at most γy/2. This is
available at sites paid directly. The stronger estimate with a second
incoming direction can instead use the unmodified target.
-/
namespace Reservations.Sites
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
theorem full_head_cap (H : ℚ) : Fh T H ≤ Gstar + γ*y/2 := by
  have bound (rows : List HeadRow) : rows.foldr (fun row acc =>
      min (min (Fterm T H row row.lo) (Fterm T H row row.hi)) acc) (0.240*T) ≤ 0.240*T := by
    induction rows with
    | nil => exact le_rfl
    | cons r rs ih => exact (min_le_right ..).trans ih
  exact (bound headRows).trans (by rw [show (0.240:ℚ) = 0.24 by norm_num]; exact smallMember.2.2.2.2.2.1.le)
end Reservations.Sites

noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests
set_option maxHeartbeats 2500000
set_option maxRecDepth 6800
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def headAtU (i : Fin L.m) (p : ℝ) : ℝ :=
  if highCount L i = 0 then 0 else if highCount L i ≤ 2 then
    max 0 ((Sites.Gstar:ℝ)-(Sites.T:ℝ)*smallEx L i-(gamma:ℝ)*((Sites.U:ℝ)-p)/2) else 0

def upperExtra (i : Fin L.m) : ℝ :=
  if highSecond L i then 0 else if highLower L rx i then 0 else
    if highCount L i ≤ 2 then (gamma:ℝ)*y/2 else 0

def residualContact (i : Fin L.m) :=
  if highCount L i = 0 then
    highZeroExtra L rx i - largeClaim L rx i - (Sites.T:ℝ)*smallEx L i
  else if usesLarge L rx i then 0
    else highAssignedExtra L rx i + upperExtra L rx i

theorem headAtU_nn (i : Fin L.m) (p : ℝ) : 0 ≤ headAtU L i p := by
  rw [headAtU]
  split_ifs <;> first | exact le_rfl | exact le_max_left ..

theorem upperExtra_bound (i : Fin L.m) :
    upperExtra L rx i ≤ (gamma:ℝ)*y/2 := by
  have h : (0:ℝ) ≤ y := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ y)
  have hy := div_nonneg (mul_nonneg gamma_nn h) (by norm_num : (0:ℝ) ≤ 2)
  rw [upperExtra]
  split_ifs <;> first | exact le_rfl | exact hy

theorem secondaryMiddle (i : Fin L.m) (h : ¬ firstLower L rx i) (hk : highCount L i ≤ 2) :
    highMiddle L rx i ≤ (Sites.Gstar:ℝ) + upperExtra L rx i := by
  rw [highMiddle,Sites.High.middle,upperExtra]
  by_cases hs : highSecond L i = true
  · rw [ite_eq_left hs,ite_eq_left hs,add_zero]
  have hl : ¬ highLower L rx i = true := fun hh => h ⟨hh,Bool.eq_false_iff.mpr hs⟩
  rw [ite_eq_right hs,ite_eq_right hs,ite_eq_right hl,ite_eq_right hl,ite_eq_left hk]
  have hb := Grid.sc_le (Sites.full_head_cap (Sites.U+1-exactRate L rx i))
  rw [Rat.cast_add,Rat.cast_div,Rat.cast_mul,show ((2:ℚ):ℝ) = 2 by norm_num] at hb
  exact hb

theorem first_bonus_le (i : Fin L.m) (p : ℝ) :
    firstBonus L i p ≤ headAtU L i p := by
  rw [firstBonus]
  split
  next h =>
    rw [headAtU,h,ite_eq_right (by decide : ¬ (1:ℕ) = 0),ite_eq_left (by decide : 1 ≤ (2:ℕ))]
    exact le_max_right ..
  exact headAtU_nn L i p

theorem lower_demand (i : Fin L.m) {p : ℝ} (hp : HighOfferAt L i p) :
    lowerSmallRow L rx i p ≤
      (Sites.r:ℝ)*p + assignedA L i + headAtU L i p + residualContact L rx i := by
  rw [lowerSmallRow,assignedA,residualContact]
  by_cases hk : highCount L i = 0
  · have hz : p = 0 := by
      rcases hp with h|⟨v,hv,_⟩
      · exact h.1
      rw [card_eq_zero.mp hk] at hv
      exact (notMem_empty _ hv).elim
    rw [ite_eq_left hk,ite_eq_left hk]
    by_cases hu : usesLarge L rx i
    · rw [ite_eq_left hu,ite_eq_left hk,← zero_large L rx i hu]
      linarith only [headAtU_nn L i p,congrArg (fun v : ℝ => (Sites.r:ℝ)*v) hz]
    rw [ite_eq_right hu,largeClaim,ite_eq_right hu]
    split
    · rw [firstSmall,ite_eq_left hk]
      linarith only [headAtU_nn L i p,congrArg (fun v : ℝ => (Sites.r:ℝ)*v) hz]
    rw [highSmallRow,ite_eq_left hk]
    linarith only [headAtU_nn L i p,congrArg (fun v : ℝ => (Sites.r:ℝ)*v) hz]
  simp only [ite_eq_right hk]
  by_cases hu : usesLarge L rx i
  · rw [ite_eq_left hu,ite_eq_left hu]
    linarith only [first_bonus_le L i p]
  simp only [ite_eq_right hu]
  by_cases hf : firstLower L rx i
  · rw [ite_eq_left hf,firstSmall,ite_eq_right hk,upperExtra,ite_eq_left hf.1]
    split_ifs <;> linarith only [first_bonus_le L i p]
  rw [ite_eq_right hf,highSmallRow,ite_eq_right hk]
  by_cases h2 : highCount L i ≤ 2
  · rw [ite_eq_left h2]
    have hh : (Sites.Gstar:ℝ)-(Sites.T:ℝ)*smallEx L i-(gamma:ℝ)*((Sites.U:ℝ)-p)/2 ≤
        headAtU L i p := by rw [headAtU,ite_eq_right hk,ite_eq_left h2]; exact le_max_right ..
    obtain ⟨hc,hU,_⟩ := small_price_facts
    have hm := secondaryMiddle L rx i hf h2
    split <;> linarith only [hm,hh,mul_nonneg hc hU]
  rw [ite_eq_right h2,upperExtra,ite_eq_right h2]
  split_ifs <;> linarith only [headAtU_nn L i p]

end Reservations.Assembly
