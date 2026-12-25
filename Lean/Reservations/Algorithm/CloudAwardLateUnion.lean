import CloudAwardLateNet
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Each opposite test may enlarge the witness event while retaining
the prescribed one-sided dependence on the lower designation. -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {n : ℕ}
    {j t m a : J} {e u v : Bool} {y : A} {f : Price J A}
namespace Late
open Award

def Priced (C : Source D) (μ : Mean J A) (q : D.SinglePair j) (V : Event J A)
    (c : A) (r : ℝ) :=
  ∃ B : Event J A, Knows C (D.ht q.i) 8 B ∧ safe q B ∧
    toll μ q (fun z => B z ∧ ¬ V z) +
      2 * cost μ none (unpaid C q.k c (fun z => V z ∨ B z)) ≤ r

variable (H : FairLaw C μ) {q : D.SinglePair j} {V : Event J A}
include H

theorem toll_union {B L : Event J A} (sub : ∀ z, V z → L z) :
    toll μ q (fun z => L z ∨ B z) ≤ toll μ q L + toll μ q (fun z => B z ∧ ¬V z) := by
  rw [toll,toll,toll,←H.add]
  apply H.mono
  intro z
  rw [←mul_add,←mul_add]
  have pos := (miss_bounds (D.mark q.k) z.x).1
  apply mul_le_mul_of_nonneg_left _ (by linarith only [(miss_bounds (D.mark q.i) z.x).2])
  apply mul_le_mul_of_nonneg_left _ pos
  by_cases h : L z
  · simp only [h,true_or]
    exact le_add_of_nonneg_right (ind_nonneg _)
  have e : ¬V z := mt (sub z) h
  simp [h,e,ind]

theorem enlarge (U : Finset A) (known : Knows C (D.ht q.i) 8 V)
    (flip : safe q V) {r : ℝ} (prices : ∀ c ∈ U, Priced C μ q V c r) :
    ∃ L : Event J A, Knows C (D.ht q.i) (8+8*U.card) L ∧ safe q L ∧ (∀ z, V z → L z) ∧
      toll μ q L + 2 * ∑ c ∈ U, cost μ none (unpaid C q.k c L) ≤ toll μ q V + U.card * r := by
  induction U using Finset.induction with
  | empty => exact ⟨V,by simpa using known,flip,fun _ => id,by simp⟩
  | @insert c U hc ih =>
    obtain ⟨L,k,good,sub,bound⟩ := ih (fun y hy => prices _ (mem_insert_of_mem hy))
    obtain ⟨B,kb,sb,price⟩ := prices c (mem_insert_self ..)
    refine ⟨fun z => L z ∨ B z,(k.pair kb Or).mono le_rfl (by rw [card_insert_of_notMem hc];omega),
      fun z hz => Or.imp (good z hz) (sb z hz),fun z w => .inl (sub z w),?_⟩
    have p := toll_union (q:=q) (B:=B) H sub
    have v : cost μ none (unpaid C q.k c (fun z => L z ∨ B z)) ≤
        cost μ none (unpaid C q.k c (fun z => V z ∨ B z)) := by
      apply Award.mono H
      exact fun z h => ⟨h.1,h.2.1,fun u => h.2.2 (u.imp_left (sub z))⟩
    have old : ∑ a ∈ U, cost μ none (unpaid C q.k a (fun z => L z ∨ B z)) ≤
        ∑ a ∈ U, cost μ none (unpaid C q.k a L) := by
      exact sum_le_sum fun _ _ => Award.mono H none (fun _ h => ⟨h.1,h.2.1,fun u => h.2.2 (.inl u)⟩)
    rw [sum_insert hc,card_insert_of_notMem hc,Nat.cast_add,Nat.cast_one]
    linarith only [p,v,old,bound,price]

theorem priced (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i)) (R : Readable C)
    (known : Knows C (D.ht q.i) 8 V) (flip : safe q V) (cov : covers C q V)
    {rate r : ℝ} (pos : 0 ≤ r) (prices : ∀ c ∈ C.δ.red q.k q.c, Priced C μ q V c r)
    (budget : toll μ q V + 2*r ≤ 3/4 - 4*rate) : target C μ q rate := by
  let U := C.δ.red q.k q.c
  have small : U.card ≤ 2 := C.δ.red_two _ _
  obtain ⟨L,k,s,sub,bound⟩ := enlarge H U known flip prices
  refine target_of_toll H g hb R (k.mono le_rfl (by omega)) s ?_
  have rest : cost μ none (residual C q L) ≤ ∑ c ∈ U, cost μ none (unpaid C q.k c L) := by
    simp only [cost_none]
    rw [←H.sum U (fun c z => ind (unpaid C q.k c L z))]
    apply H.mono
    intro z
    by_cases h : residual C q L z
    · obtain ⟨c,hc,e⟩ := (cov z h.1.2).resolve_left (mt (sub z) h.2)
      exact le_trans (ind_imp (fun _ => show unpaid C q.k c L z from ⟨h.1.1,e,h.2⟩))
        (single_le_sum (fun _ _ => ind_nonneg _) hc)
    rw [ind_zeroP h]
    exact sum_nonneg fun _ _ => ind_nonneg _
  have sz : (U.card : ℝ) ≤ 2 := by exact_mod_cast small
  linarith only [bound,rest,budget,mul_le_mul_of_nonneg_right sz pos]

theorem basic {r : ℝ} {c : A}
    (h : cost μ none (unpaid C q.k c V) ≤ r) : Priced C μ q V c (2*r) := by
  refine ⟨fun _ => False,(Knows.const _ _ _).mono le_rfl (by decide),fun _ _ => id,?_⟩
  simp only [toll,false_and,ind_zeroP (id : ¬False),mul_zero,H.unit,zero_add,or_false]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end Late
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.Late.priced
