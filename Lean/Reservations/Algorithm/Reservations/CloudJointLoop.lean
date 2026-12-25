import Reservations.ConnectorOrder

/-! # A sequential solver for causal finite plans

A round computes one coordinate of the planning oracle and replaces
just that coordinate of the current vector. This counts evaluations
of the planning oracle, independently of the cost of one evaluation. -/
namespace Reservations.Incidence.Plan.Attachments.Connectors
namespace Sequential
variable {α : Type*} {k : ℕ}

structure State (α : Type*) (k : ℕ) where
  answer : Fin k → α
  calls : ℕ

/-- Compute the first t coordinates, starting from an arbitrary seed.
The oracle is evaluated once before each point update. -/
def run (g : (Fin k → α) → Fin k → α) (seed : Fin k → α) : ℕ → State α k
  | 0 => ⟨seed,0⟩
  | t+1 =>
    let prev := run g seed t
    if h : t < k then
      let i : Fin k := ⟨t,h⟩
      let result := g prev.answer i
      ⟨Function.update prev.answer i result,prev.calls+1⟩
    else prev

variable (g : (Fin k → α) → Fin k → α) (seed : Fin k → α)
  (past : ∀ a b i, (∀ j, j < i → a j = b j) → g a i = g b i)

theorem calls (t : ℕ) (ht : t ≤ k) : (run g seed t).calls = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run]
    simp only [dite_eq_left (show t < k by omega),ih (by omega)]

include past in
theorem prefix_fixed (t : ℕ) (ht : t ≤ k) (i : Fin k) (hi : i.val < t) :
    (run g seed t).answer i = g (run g seed t).answer i := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    have lt : t < k := by omega
    let l : Fin k := ⟨t,lt⟩
    let a := (run g seed t).answer
    let b := Function.update a l (g a l)
    have stable : ∀ j, j < l → a j = b j :=
      fun j hj => (Function.update_of_ne (ne_of_lt hj) _ _).symm
    rw [run]
    simp only [dite_eq_left lt]
    change b i = g b i
    have le : i ≤ l := show i.val ≤ t by omega
    rw [←past a b i (fun j hj => stable j (hj.trans_le le))]
    rcases le.eq_or_lt with rfl|li
    · exact Function.update_self ..
    exact (stable i li).symm.trans (ih lt.le i li)

include past in
theorem finish : (run g seed k).calls = k ∧
    ∀ i, (run g seed k).answer i = g (run g seed k).answer i :=
  ⟨calls g seed k le_rfl, fun i => prefix_fixed g seed past k le_rfl i i.isLt⟩

include past in
theorem unique (a b : Fin k → α) (fa : ∀ i, a i = g a i) (fb : ∀ i, b i = g b i) : a = b := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih => exact (fa i).trans ((past a b i ih).trans (fb i).symm)

include past in
theorem seed_independent (other : Fin k → α) :
    (run g seed k).answer = (run g other k).answer :=
  unique g past _ _ (finish g seed past).2 (finish g other past).2

end Sequential
end Reservations.Incidence.Plan.Attachments.Connectors
#print axioms Reservations.Incidence.Plan.Attachments.Connectors.Sequential.finish
#print axioms Reservations.Incidence.Plan.Attachments.Connectors.Sequential.seed_independent
