import Reservations.CloudCycleTwoColors

/-! # Computing the two classes from a table of separating cuts

Rows are given in decreasing site order. To color a specified row we follow
only the recursive branch that contains it. The state keeps the ordered pair
protected in the current blue class and whether the current colors are swapped.
A single branch inspection discards the first row, even on malformed data. -/
namespace Reservations.Paper.Cable.Coloring
abbrev Key := ℕ × ℕ
abbrev Row := ℕ × Key × Key × Key × List Key
abbrev State := List Row × Bool × Key × Key

def x (i : Row) := i.2.1
def y (i : Row) := i.2.2.1
def z (i : Row) := i.2.2.2.1
def shade (i : Row) (a : Key) := i.2.2.2.2.contains a

def side (i : Row) (u v : Key) := shade i (if u = z i then v else u)
def here (i j : Row) := side i (x j) (y j)
def branch (i : Row) (d : Bool) (l : List Row) :=
  l.filter fun j => here i j == d
def other (i : Row) (d : Bool) := if d then y i else x i
def stay (i : Row) (u v : Key) :=
  if u = z i then v else if shade i v = side i u v then v else z i

def advance (t i : Row) (l : List Row) (b : Bool) (u v : Key) : State :=
  let a := here i t
  let d := side i u v
  if a = d then (branch i a l, b, u, stay i u v)
  else (branch i a l, !b, other i d, z i)

def step (t : Row) (s : State) : State :=
  let i := s.1.headD default
  if s.1.isEmpty || t.1 == i.1 then s else advance t i s.1.tail s.2.1 s.2.2.1 s.2.2.2

def start (l : List Row) : State := (l, true, (0,0), (0,1))
def color (l : List Row) (t : Row) := ((step t)^[l.length] (start l)).2.1
def chosen (b : Bool) (l : List Row) := (l.filter fun t => color l t == b).map Prod.fst

/-- Recursive description used to verify the state machine. -/
def eval : ℕ → List Row → Key → Key → Row → Bool
  | 0, _, _, _, _ => true
  | _ + 1, [], _, _, _ => true
  | k + 1, i :: l, u, v, t =>
    if t.1 = i.1 then true
    else if here i t = side i u v then eval k (branch i (side i u v) l) u (stay i u v) t
    else !(eval k (branch i (!(side i u v)) l) (other i (side i u v)) (z i) t)

theorem run (k : ℕ) (l : List Row) (u v : Key) (t : Row) (b : Bool) :
    ((step t)^[k] (l,b,u,v)).2.1 = if b then eval k l u v t else !(eval k l u v t) := by
  induction k generalizing l u v b with
  | zero => cases b <;> rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases l with
    | nil =>
      rw [show step t ([],b,u,v) = ([],b,u,v) by simp [step],
        Function.iterate_fixed (show step t ([],b,u,v) = ([],b,u,v) by simp [step])]
      cases b <;> rfl
    | cons i l =>
      rw [eval]
      by_cases e : t.1 = i.1
      · simp only [step,List.isEmpty_cons,List.headD_cons,e,beq_self_eq_true,
          Bool.false_or,↓reduceIte]
        rw [Function.iterate_fixed (show step t (i::l,b,u,v) = (i::l,b,u,v) by
          simp [step,e])]
        cases b <;> rfl
      rw [show step t (i::l,b,u,v) = advance t i l b u v by simp [step,e]]
      simp only [e,↓reduceIte]
      unfold advance
      dsimp only
      by_cases d : here i t = side i u v
      · simp only [d,↓reduceIte]
        exact ih _ _ _ _
      have nd : here i t = !(side i u v) := by
        cases ha : here i t <;> cases hb : side i u v <;> simp_all
      rw [ite_eq_right d,ite_eq_right d,nd,ih]
      cases b <;> simp

theorem color_eq (l : List Row) (t : Row) :
    color l t = eval l.length l (0,0) (0,1) t := run l.length l (0,0) (0,1) t true

end Reservations.Paper.Cable.Coloring
#print axioms Reservations.Paper.Cable.Coloring.color_eq
