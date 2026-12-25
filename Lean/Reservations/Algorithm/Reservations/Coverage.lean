import Reservations.ExceptionalPair

/-!
# Covered active pairs and charged pairs

The two single-panel exceptions have a larger initial sum. It covers
one full unit even after the largest rebate. A child's saving can arise
only on an uncovered panel. All remaining covered sums are monotone.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed.Table
open scoped Classical
set_option maxHeartbeats 1400000

def protectedPair (L k : ℕ) : Prop :=
  ((L = 100 ∨ L = 200) ∧ paidPair (k/10) (k%10) = true ∧
    (2 < k/10 ∨ 2 < k%10)) ∨ (300 ≤ L ∧ doubleCovered k = true)

theorem protected_cell {L : ℕ} {C n : Bool} {c : Cell} (h : validActive L C n c = true)
    (hp : protectedPair L c.key) :
    3*d ≤ c.left+c.right := by
  have eq : c.neg n+c.pos n = c.left+c.right := by cases n <;> first | rfl | exact add_comm _ _
  rw [← eq]
  simp only [validActive,Bool.and_eq_true] at h
  rcases hp with ⟨l,e,k⟩|⟨l,e⟩
  · have hs := h.1.1.1.2
    have ne : (L == 100 || L == 200) = true := by simpa using l
    rw [ite_eq_left ne] at hs
    simp only [Bool.and_eq_true] at hs
    have hv := hs.1.1.1.2
    simp [e] at hv
    omega
  · have hv := h.1.1.2
    simpa [e,l.not_gt] using hv

theorem surplus_cell {L : ℕ} {C n : Bool} {c : Cell} (h : validActive L C n c = true)
    (hl : L = 100) (hk : c.key = 55 ∨ c.key = 33) :
    8*d ≤ c.left+c.right := by
  have eq : c.neg n+c.pos n = c.left+c.right := by cases n <;> first | rfl | exact add_comm _ _
  rw [← eq]
  have hp := single_check h (.inl hl) (by rcases hk with e|e <;> rw [e] <;> decide)
  rcases hk with e|e <;> rw [e] at hp <;>
    norm_num [floorOf,unit,d] at hp ⊢ <;> omega

namespace System
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  {j : J} {p : D.Profile j} {x : Mask A} {s : J → Bool}

def Profile.protectedAt (p : D.Profile j) (x : Mask A) (s : J → Bool) :=
  protectedPair (number p.code) (p.item x s).key

theorem pair_min (Z : D.Family) (act : x (D.mark j) = 0) (z : ℤ)
    (h : z ≤ ((Z j).item x s).left+((Z j).item x s).right) :
    (z:ℝ)/(unit:ℝ) ≤ booked Z j true x s+booked Z j false x s := by
  let p := Z j
  have he (a : Fin 3) :
      (z:ℝ) ≤ ((Z j).ledger Z x s a true:ℝ)+((Z j).ledger Z x s a false:ℝ) := by
    have he : z ≤ p.ledger Z x s a true + p.ledger Z x s a false := by
      rw [p.ledger_sum Z x s a act,debit_sum]
      exact h.trans (le_add_of_nonneg_right (by positivity))
    exact_mod_cast he
  norm_num [booked,padding,unit]
  linarith only [he 0,he 1,he 2]

variable [Fintype J]

theorem Settlement.charge_bound (a : Settlement p) (x : Mask A) (s : J → Bool)
    (h : p.protectedAt x s) (hc : 0 < a.claim x s) :
    a.claim x s ≤ 5/6 ∧ number p.code = 100 ∧
      ((p.item x s).key = 55 ∨ (p.item x s).key = 33) := by
  cases a with
  | zero a => simp [claim] at hc
  | plain _ _ => simp [claim] at hc
  | single a =>
    have he := a.rangeB x s
    have hf := a.rangeC x s
    refine ⟨?_,a.layout,?_⟩
    · unfold claim
      by_cases h : (p.item x s).key = 55
      · norm_num [Profile.event,ind,h] at he hf
        linarith
      · simp [Profile.event,ind,h] at hf
        have hx : a.excessB x s ≤ 1 := he.2.trans (ind_le_one _)
        linarith
    · by_contra! ne
      simp [Profile.event,ind,ne.1,ne.2] at he hf
      unfold claim at hc
      linarith
  | child a =>
    have he := a.savingRange x s
    have hn : (p.item x s).key = 5565 ∨ (p.item x s).key = 6555 := by
      by_contra! ne
      simp [Profile.jointC,Profile.event,ind,ne.1,ne.2] at he
      unfold claim at hc
      linarith
    have hl : 300 ≤ number p.code := by have ho := a.layout; omega
    unfold Profile.protectedAt protectedPair at h
    have hx := (h.resolve_left (by rintro ⟨h,_⟩; omega)).2
    rcases hn with k|k <;> rw [k] at hx <;> exact (by contradiction)

theorem settled_cover (Z : D.Family) (v : Statements Z) (reg : D.Regular)
    (hh : D.Distinct) (act : x (D.mark j) = 0) (h : (Z j).protectedAt x s) :
    1/2 ≤ firm Z v j true x s + firm Z v j false x s := by
  rw [actual_change Z v act]
  have test := (Z j).price_cell true s act
  have he := (v j).relief reg hh x s act
  by_cases hc : 0 < (v j).claim x s
  · obtain ⟨hu,hl,hk⟩ := (v j).charge_bound x s h hc
    have hp := pair_min Z act _ (surplus_cell test hl hk)
    norm_num [unit,Signed.Table.d] at hp
    linarith only [hu,he,hp]
  · have hp := pair_min Z act _ (protected_cell test h)
    norm_num [unit,Signed.Table.d] at hp
    linarith only [he,hp,hc]

end System
end Reservations.Selection
#print axioms Reservations.Selection.System.settled_cover
