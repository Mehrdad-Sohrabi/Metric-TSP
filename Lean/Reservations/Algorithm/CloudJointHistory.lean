import Reservations.CloudJointLoop

/-! # Computing the plan with a list of parity pairs

The state contains just the parities already recorded, with the most recent
entry first. The solver needs no representation of a function space.
Coordinates without an entry default to active. -/

namespace Reservations.Paper.Cable
open Incidence.Plan.Attachments.Connectors

abbrev Bits := Bool × Bool
abbrev History := List Bits

def decode (b : Bits) : Action :=
  if b.1 then .offLeft else if b.2 then .offRight else .on

def read (k : ℕ) (s : History) (i : Fin k) : Action :=
  decode (s.reverse.getD i.val (false,false))

variable {α : Type} (count : α → ℕ) (probe : α × History → Bits)

def step (a : α) (s : History) : History := probe (a,s) :: s

def history (a : α) (t : ℕ) : History := (step probe a)^[t] []

def compute (a : α) : History := history probe a (count a)

variable (a : α) {k : ℕ}

theorem length_history (t : ℕ) : (history probe a t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [history, Function.iterate_succ_apply',step,List.length_cons]
    exact congrArg Nat.succ ih

theorem read_old {s : History} (b : Bits) {i : Fin k} (lt : i.val < s.length) :
    read k (b :: s) i = read k s i := by
  have h : i.val < s.reverse.length := by simpa
  simp only [read,List.reverse_cons,List.getD_eq_getElem?_getD,List.getElem?_append_left h]

theorem read_new {s : History} (b : Bits) {i : Fin k} (eq : i.val = s.length) :
    read k (b :: s) i = decode b := by
  have h : s.reverse.length ≤ i.val := by simp [eq]
  simp only [read,List.reverse_cons,List.getD_eq_getElem?_getD,List.getElem?_append_right h]
  simp [eq]

variable (g : (Fin k → Action) → Fin k → Action)
  (past : ∀ x y i, (∀ j, j < i → x j = y j) → g x i = g y i)
  (correct : ∀ s : History, ∀ i : Fin k, s.length = i.val →
    decode (probe (a,s)) = g (read k s) i)

include past correct in
theorem prefix_fixed (t : ℕ) (i : Fin k) (hi : i.val < t) :
    read k (history probe a t) i = g (read k (history probe a t)) i := by
  induction t with
  | zero => omega
  | succ t ih =>
    let s := history probe a t
    let b := probe (a,s)
    have n : s.length = t := length_history probe a t
    have next : history probe a (t+1) = b :: s := Function.iterate_succ_apply' .. 
    have stable : ∀ j, j < i → read k s j = read k (b :: s) j :=
      fun j hj => (read_old b (i:=j) (by rw [n]; omega)).symm
    rw [next,←past _ _ i stable]
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with h|h
    · exact (read_new b (h.trans n.symm)).trans (correct s i (n.trans h.symm))
    exact (read_old b (h.trans_eq n.symm)).trans (ih h)

include past correct in
theorem compute_spec (size : count a = k) (seed : Fin k → Action) :
    read k (compute count probe a) = (Sequential.run g seed k).answer := by
  rw [compute,size]
  exact Sequential.unique g past _ _
    (fun i => prefix_fixed probe a g past correct k i i.isLt)
    (Sequential.finish g seed past).2

end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.compute_spec
