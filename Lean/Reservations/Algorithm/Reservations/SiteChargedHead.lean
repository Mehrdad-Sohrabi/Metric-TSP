import Reservations.SiteHighSettlement
import Reservations.SiteHighDiscount
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Head term with signed shortfalls retained

Only the one-assignment row uses the bonus when the first lower formula
is active. Otherwise both counts one and two carry it. A negative value
is a genuine saving, available to pay the restoration at that member.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2500000
set_option maxRecDepth 6800
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def charged (i : Fin L.m) :=
  highCount L i = 1 ∨ (highCount L i = 2 ∧ ¬ firstLower L rx i)

def chargedHead (i : Fin L.m) (p : ℝ) :=
  if charged L rx i then (Sites.Gstar:ℝ)-(Sites.T:ℝ)*smallEx L i -
    (gamma:ℝ)*((Sites.U:ℝ)-p)/2 else 0

theorem charged_lower_demand (i : Fin L.m) {p : ℝ} (hp : HighOfferAt L i p) :
    lowerSmallRow L rx i p ≤
      (Sites.r:ℝ)*p + assignedA L i + chargedHead L rx i p + residualContact L rx i := by
  by_cases hk : highCount L i = 0
  · have hh := lower_demand L rx i hp
    simpa only [chargedHead,charged,headAtU,hk,ite_true,ite_false,
      show ¬ (0:ℕ) = 1 by decide,show ¬ (0:ℕ) = 2 by decide,false_and,or_false] using hh
  rw [lowerSmallRow,assignedA,residualContact,chargedHead,charged]
  simp only [ite_eq_right hk]
  by_cases hu : usesLarge L rx i
  · have hf := large_first L rx i hu
    simp only [ite_eq_left hu,hf,not_true_eq_false,and_false,or_false,firstBonus]
    linarith
  simp only [ite_eq_right hu]
  by_cases hf : firstLower L rx i
  · have he : upperExtra L rx i = 0 := by simp [upperExtra,hf.1]
    simp only [hf,ite_true,not_true_eq_false,and_false,or_false,firstSmall,firstBonus,
      ite_eq_right hk,he]
    linarith
  simp only [hf,ite_false,not_false_eq_true,and_true,highSmallRow,ite_eq_right hk]
  by_cases h2 : highCount L i ≤ 2
  · rw [ite_eq_left h2,ite_eq_left (by omega : highCount L i = 1 ∨ highCount L i = 2)]
    obtain ⟨hc,hU,_⟩ := small_price_facts
    have hm := secondaryMiddle L rx i hf h2
    split <;> linarith only [hm,mul_nonneg hc hU]
  rw [ite_eq_right h2,ite_eq_right (by omega : ¬ (highCount L i = 1 ∨ highCount L i = 2)),
      upperExtra,ite_eq_right h2]
  split_ifs <;> linarith

variable {L rx} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
  {t l w : Fin L.m → ℝ} {C : ChildTrees D}

theorem charged_settlement (rx : RationalData x) (H : (fundedRequests L p q t l w).Selection)
    (E : H.plan.Placed C) (ht : HighDirections L t) {i : Fin L.m} (hi : highSingle L i) :
    discountedSiteCost L rx p q t l i ≤
      (fundedRequests L p q t l w).ordinary i + H.fixed E i +
        (chargedHead L rx i (t i) - highExteriorReturn L i) +
        residualHigh L rx i (l i) (w i) := by
  have ha := high_ordinary H E ht hi
  have hd := charged_lower_demand L rx i ((ht i).1 hi)
  rw [discountedSiteCost,siteReturn,ite_eq_left hi,lowerNetSiteCost,ite_eq_left hi,lowerHighRow,
    residualHigh,contactGap]
  linarith only [ha,hd]

end Reservations.Assembly
