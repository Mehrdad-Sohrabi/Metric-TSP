import Reservations.Advance

/-!
# The alternate crossing distribution

At zero interval mass all probability goes to the null draw. Otherwise
the probability of a draw is the minimum of one and the scaled interval
mass. This also proves the incident mass bound for every later child.
-/
noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1300000
variable {n : ℕ} {P U Q Y : Shore n} {x : Vec n} {lam : ℝ}

/-- The set B designates interval labels. Only the ones crossing the
specified child are included in this lottery. -/
def intervalMass (x : Vec n) (P U : Shore n) (B : Finset (Label n)) :=
  ∑ e ∈ inner P U, if e ∈ B then x e else 0

def alternateWeight (x : Vec n) (lam : ℝ) (P U : Shore n) (B : Finset (Label n))
    (e : Label n) :=
  let z := intervalMass x P U B
  if e ∈ B then min 1 (lam*z) * x e / z else 0

variable (B : Finset (Label n))

theorem alternateWeight_bounds (hx : x ∈ subtourLP n) (hl : 0 ≤ lam)
    (P U : Shore n) (e : Label n) :
    0 ≤ alternateWeight x lam P U B e ∧ alternateWeight x lam P U B e ≤ lam * x e := by
  let z := intervalMass x P U B
  have hz : 0 ≤ z := sum_nonneg fun e _ => by split; exact hx.1 _; exact le_rfl
  have ha : 0 ≤ min 1 (lam*z) := le_min zero_le_one (mul_nonneg hl hz)
  have he := hx.1 e
  change 0 ≤ (if e ∈ B then min 1 (lam*z) * x e / z else 0) ∧
    (if e ∈ B then min 1 (lam*z) * x e / z else 0) ≤ lam * x e
  split
  · refine ⟨div_nonneg (mul_nonneg ha he) hz,?_⟩
    rcases hz.eq_or_lt with hz|hz
    · rw [← hz,div_zero]; exact mul_nonneg hl he
    · apply (div_le_iff₀ hz).mpr
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) he
  · exact ⟨le_rfl,mul_nonneg hl he⟩

theorem alternateWeight_total (hx : x ∈ subtourLP n) (_hl : 0 ≤ lam) (P U : Shore n) :
    ∑ e : ↥(inner P U), alternateWeight x lam P U B e.val =
      min 1 (lam * intervalMass x P U B) := by
  let z := intervalMass x P U B
  let a := min 1 (lam*z)
  have hz : 0 ≤ z := sum_nonneg fun e _ => by split; exact hx.1 _; exact le_rfl
  rw [sum_coe_sort (inner P U) (alternateWeight x lam P U B)]
  calc
    _ = ∑ e ∈ inner P U, (a / z) * (if e ∈ B then x e else 0) := by
      apply sum_congr rfl
      intro e _
      change (if e ∈ B then a * x e / z else 0) = _
      split <;> ring
    _ = a / z * z := (mul_sum _ _ _).symm
    _ = _ := by
      rcases hz.eq_or_lt with hz | hz
      · change a / z * z = a
        simp [a,← hz]
      · exact div_mul_cancel₀ _ hz.ne'

def alternateLaw (hx : x ∈ subtourLP n) (hl : 0 ≤ lam) (P U : Shore n) :
    Law (Draw P U) where
  mass
    | .none => 1 - min 1 (lam*intervalMass x P U B)
    | .some e => alternateWeight x lam P U B e.val
  nonneg := by
    rintro (_|e)
    · exact sub_nonneg.mpr (min_le_left _ _)
    · exact (alternateWeight_bounds B hx hl P U e.val).1
  normalized := by
    rw [Fintype.sum_option]
    change 1 - min 1 (lam*intervalMass x P U B) +
      (∑ e : ↥(inner P U), alternateWeight x lam P U B e.val) = 1
    rw [alternateWeight_total B hx hl,sub_add_cancel]

theorem alternate_expectation (hx : x ∈ subtourLP n) (hl : 0 ≤ lam)
    (P U : Shore n) (E : Finset (Label n)) :
    (alternateLaw B hx hl P U).avg (fun w => (count (alternate w) E : ℝ)) =
      ∑ e ∈ inner P U ∩ E, alternateWeight x lam P U B e := by
  rw [Law.avg,Fintype.sum_option]
  have hz : count (alternate (P := P) (U := U) .none) E = 0 := rfl
  rw [hz,Nat.cast_zero,mul_zero,zero_add]
  rw [← filter_mem_eq_inter,sum_filter]
  rw [← sum_coe_sort (inner P U) (fun e => if e ∈ E then alternateWeight x lam P U B e else 0)]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e.val ∈ E <;>
    simp [alternateLaw,alternate,count,Multiset.filter_singleton,he]

theorem alternate_risk (hx : x ∈ subtourLP n) (hl : 0 ≤ lam) (P U : Shore n)
    {F : Finset (Label n)} (sub : inner P U ⊆ F) (E : Finset (Label n)) :
    (alternateLaw B hx hl P U).avg (fun w => (count (alternate w) E : ℝ)) ≤
      lam * ∑ e ∈ F ∩ E, x e := by
  rw [alternate_expectation,mul_sum]
  exact le_trans (sum_le_sum fun e _ => (alternateWeight_bounds B hx hl P U e).2)
    (sum_le_sum_of_subset_of_nonneg (inter_subset_inter_right sub)
      (fun e _ _ => mul_nonneg hl (hx.1 e)))

end Reservations.Exterior.Exchange
