import CloudCoverFairCombinations
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Each nonzero test has zero character average in the generated
sample. The averaging function is linear on all real observables. -/
noncomputable section
namespace Reservations.Paper.Fair
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800

def sign (b : Bool) : ℝ := if b then -1 else 1

def char (n : ℕ) (t : Bits) (x : Bits) : ℝ := sign (eval n x t)

def average (W : Rows) (f : Bits → ℝ) := (W.map f).sum / W.length

theorem average_const (W : Rows) (h : 0 < W.length) (c : ℝ) : average W (fun _ => c) = c := by
  have aux (L : Rows) : (L.map fun _ => c).sum = (L.length:ℝ) * c := by
    induction L with
    | nil => simp
    | cons a L hl => simp [hl,add_mul,add_comm]
  rw [average,aux,div_eq_iff (by exact_mod_cast h.ne')]
  exact mul_comm _ _

theorem average_add (W : Rows) (f g : Bits → ℝ) :
    average W (fun x => f x + g x) = average W f + average W g := by
  have aux (L : Rows) : (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
    induction L with
    | nil => simp
    | cons a L hl => simp only [List.map_cons,List.sum_cons,hl]; ring
  simp only [average,aux,add_div]

theorem average_mul (W : Rows) (c : ℝ) (f : Bits → ℝ) :
    average W (fun x => c * f x) = c * average W f := by
  have aux (L : Rows) : (L.map fun x => c * f x).sum = c * (L.map f).sum := by
    induction L with
    | nil => simp
    | cons a L hl => simp only [List.map_cons,List.sum_cons,hl,mul_add]
  rw [average,average,aux,mul_div_assoc]

theorem char_shift (n : ℕ) (a b x : Bits) :
    char n (xorBits n a b) x = char n a x * char n b x := by
  unfold char
  rw [eval_add]
  cases eval n x a <;> cases eval n x b <;> norm_num [sign]

theorem char_empty (n : ℕ) (x : Bits) : char n [] x = 1 := by simp [char,eval_zero,sign]

theorem char_sum (n : ℕ) (t : Bits) (ht : support n t = t) (W : Rows) :
    (W.map (char n t)).sum = (W.length:ℝ) - 2 * count t W := by
  induction W with
  | nil => simp [count]
  | cons x W ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.cast_add,Nat.cast_one,char,eval_eq n _ t ht]
    cases h : hit x t <;> simp only [count,List.filter_cons,h,if_true,Bool.false_eq_true,if_false,
      sign,List.length_cons,Nat.cast_add,Nat.cast_one] <;> ring

theorem average_char {n k : ℕ} {L : Rows} (t : Bits) (ht : t ∈ combinations n L k) :
    average (sample n L k) (char n t) = if t = [] then 1 else 0 := by
  by_cases h : t = []
  · subst t
    rw [show char n [] = fun _ => 1 from funext (char_empty n),
      average_const _ (sample_size n L k).1,if_pos rfl]
  have ht' : t ∈ tests n L k := List.mem_filter.mpr ⟨ht,by simp [h]⟩
  have he : 2 * (count t (sample n L k) : ℝ) = ((sample n L k).length:ℝ) := by
    exact_mod_cast world_fair (valid_tests n L k) t ht'
  rw [average,char_sum n t (support_fixed n L k t ht),he,sub_self,zero_div,if_neg h]

theorem included {n k : ℕ} {L : Rows} {t : Bits} (ht : t ∈ combinations n L k) :
    t ∈ combinations n L (k+1) := by
  have eq₀ : xorBits n [] t = support n t := by
    exact List.filter_congr fun i _ => by simp
  have eq : xorBits n [] t = t := eq₀.trans (support_fixed n L k t ht)
  rw [combinations]
  exact List.mem_flatMap.mpr ⟨[],List.mem_cons_self,
    List.mem_map.mpr ⟨t,ht,eq⟩⟩

theorem included_le {n k m : ℕ} {L : Rows} {t : Bits}
    (ht : t ∈ combinations n L k) (h : k ≤ m) : t ∈ combinations n L m := by
  induction h with
  | refl => exact ht
  | step _ ih => exact included ih

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.average_char
