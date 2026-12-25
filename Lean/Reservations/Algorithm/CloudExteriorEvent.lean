import CloudExteriorDigits

/-! Refining a weighted query by an exact count. The previous constraint
is the high digit in mixed radix. The low digit is bounded by the
internal tree size. A request outside that range is rejected. -/
namespace Reservations.Exterior.Code
open Finset Trees
set_option maxHeartbeats 1400000

structure Event where
  degree : Pair → ℕ
  goal : ℕ
  good : Bool

namespace Event
variable {n : ℕ}

def Holds (E : Event) (T : Sample n) : Prop :=
  E.good = true ∧ stat E.degree T = E.goal

def restrict (E : Event) (n : ℕ) (test : Pair → Bool) (k : ℕ) : Event :=
  ⟨fun e => n * E.degree e + (test e).toNat, n * E.goal + k, E.good && decide (k < n)⟩

def guarded (E : Event) (b : Bool) : Event := ⟨E.degree,E.goal,E.good && b⟩

theorem guarded_iff (E : Event) (b : Bool) (T : Sample n) :
    (E.guarded b).Holds T ↔ E.Holds T ∧ b = true := by
  simp only [Holds,guarded,Bool.and_eq_true]
  tauto

theorem count_lt (hn : 2 ≤ n) (test : Pair → Bool) (T : Sample n) :
    stat (fun e => (test e).toNat) T < n := by
  have bound : stat (fun e => (test e).toNat) T ≤ ∑ _ ∈ T.val, (1:ℕ) := by
    refine sum_le_sum fun e _ => ?_
    change (test (code e)).toNat ≤ 1
    cases test (code e) <;> decide
  rw [sum_const,nsmul_eq_mul,mul_one,(TSPGap.mem_treeFamily.mp T.property).2.1] at bound
  norm_cast at bound
  omega

theorem restrict_iff (hn : 2 ≤ n) (E : Event) (test : Pair → Bool) (k : ℕ) (T : Sample n) :
    (E.restrict n test k).Holds T ↔ E.Holds T ∧ stat (fun e => (test e).toNat) T = k := by
  have small := count_lt hn test T
  have sum : stat (E.restrict n test k).degree T = n * stat E.degree T +
      stat (fun e => (test e).toNat) T := by
    simp only [stat,restrict,sum_add_distrib,mul_sum]
  unfold Holds
  rw [sum]
  simp only [restrict,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨good,lt⟩,eq⟩
    have low := congrArg (fun x => x % n) eq
    simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt lt] at low
    rw [low] at eq
    exact ⟨⟨good,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel eq)⟩,low⟩
  rintro ⟨⟨good,eq⟩,rfl⟩
  exact ⟨⟨good,small⟩,by rw [eq]⟩

def mass (counter : Counter) (n : ℕ) (l : List Pair) (E : Event) : ℚ :=
  if E.good then (histogram counter n (weight n l) E.degree E.goal : ℚ) /
    total counter n (weight n l) else 0

open scoped Classical in
theorem mass_eq {counter : Counter} (spec : Counts counter) (l : List (Edge n)) (E : Event) :
    E.mass counter n (l.map code) =
      ∑ T : Sample n, if E.Holds T then Trees.treeWeight l T / (∑ S : Sample n, Trees.treeWeight l S) else 0 := by
  have weighted (T : Sample n) : (raw (weight n (l.map code)) T : ℚ) =
      scale n l.length * Trees.treeWeight l T := by
    rw [raw,Nat.cast_prod]
    exact weight_eq l T
  have denom : (total counter n (weight n (l.map code)):ℚ) =
      scale n l.length * ∑ T : Sample n,Trees.treeWeight l T := by
    rw [total_eq spec,Nat.cast_sum,mul_sum]
    exact sum_congr rfl fun T _ => weighted T
  rw [mass]
  by_cases h : E.good = true
  · rw [ite_eq_left h,histogram_eq spec,Nat.cast_sum,denom,sum_div]
    refine sum_congr rfl fun T _ => ?_
    by_cases eq : stat E.degree T = E.goal
    · simp only [eq,ite_true,Holds,h,true_and,weighted]
      exact mul_div_mul_left _ _ (scale_pos _ _).ne'
    simp [Holds,eq]
  simp [h,Holds]

end Event
end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.Event.restrict_iff
#print axioms Reservations.Exterior.Code.Event.mass_eq
