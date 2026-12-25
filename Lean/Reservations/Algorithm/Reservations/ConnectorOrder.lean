import Reservations.Connectors

/-!
# Forward parity decisions on a reverse-order connector plan

A choice at step i uses the two exterior parities visible before i.
A causal family of completions has a self-consistent choice vector,
so no parity choice has to be guessed in advance.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Attachments.Connectors
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 2000000
variable {n m k : ℕ} {c x : Vec n}

inductive Action
  | on
  | offLeft
  | offRight
  deriving DecidableEq, Inhabited

def choice (l r : ℕ) : Action := if Even l then
  (if Even r then .on else .offRight) else .offLeft

theorem forward {α : Type*} [Inhabited α] (g : (Fin k → α) → Fin k → α)
    (past : ∀ a b i, (∀ j, j < i → a j = b j) → g a i = g b i) :
    ∃ a, ∀ i, a i = g a i := by
  have step (s : ℕ) : ∃ a, ∀ i : Fin k, i.val < s → a i = g a i := by
    induction s with
    | zero => exact ⟨default,fun _ h => by omega⟩
    | succ s ih =>
      obtain ⟨a,ha⟩ := ih
      let b (i : Fin k) := if i.val = s then g a i else a i
      refine ⟨b,?_⟩
      intro i hi
      have h : g a i = g b i := past a b i fun j hj => (ite_eq_right (by omega)).symm
      rw [← h]
      unfold b
      split
      · rfl
      exact ha i (by omega)
  obtain ⟨a,ha⟩ := step k
  exact ⟨a,fun i => ha i i.isLt⟩

structure Family (n m k : ℕ) where
  plan : (Fin k → Action) → Plan n m
  tests : ∀ a, Attachments (plan a) k
  orders : ∀ a, Connectors (tests a)
  U : Fin k → Finset (Fin n)
  V : Fin k → Finset (Fin n)
  active : ∀ a i, i ∈ (orders a).active ↔ a i = .on
  sides : ∀ a i, (tests a).U i = if a i = .offRight then V i else U i

namespace Family
variable (F : Family n m k)

def K (a : Fin k → Action) :=
  (choose_pairs (F.tests a).core (F.plan a).a (F.plan a).b (F.plan a).U
    (F.plan a).across (F.plan a).away (F.plan a).earlier univ).choose

def outside (a : Fin k → Action) := (F.orders a).exterior (F.K a)

def visible (a : Fin k → Action) (i : Fin k) :=
  choice (crossings (F.U i) (F.outside a)) (crossings (F.V i) (F.outside a))

def Causal : Prop :=
  ∀ a b i, (∀ j, j < i → a j = b j) → F.visible a i = F.visible b i

theorem commit (h : F.Causal) :
    ∃ a, (F.orders a).decisions (F.K a) := by
  obtain ⟨a,ha⟩ := forward F.visible h
  refine ⟨a,?_⟩
  intro i
  have hh := ha i
  unfold visible choice at hh
  simp only [F.active,F.sides,show (F.orders a).exterior (F.K a) = F.outside a from rfl]
  by_cases l : Even (crossings (F.U i) (F.outside a))
  · by_cases r : Even (crossings (F.V i) (F.outside a))
    · simp [l,r] at hh
      simp [hh,l]
    simp [l,r] at hh
    simpa [hh] using Nat.not_even_iff_odd.mp r
  simp [l] at hh
  simpa [hh] using Nat.not_even_iff_odd.mp l

theorem tour (h : F.Causal) (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e) :
    ∃ a, let P := F.plan a
      let C := F.orders a
      TourAt c (cost d C.remainder + lpCost c x / 2 -
        (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) +
        ∑ i, C.expense x d i) := by
  obtain ⟨a,ha⟩ := F.commit h
  obtain ⟨R,hs,ho⟩ := (choose_pairs (F.tests a).core (F.plan a).a (F.plan a).b (F.plan a).U
    (F.plan a).across (F.plan a).away (F.plan a).earlier univ).choose_spec
  exact ⟨a,(F.orders a).tour hn hc hx d hd (R:=R)
    (fun i => hs i (mem_univ _)) (fun i => ho i (mem_univ _)) ha⟩

end Family
end Reservations.Incidence.Plan.Attachments.Connectors
