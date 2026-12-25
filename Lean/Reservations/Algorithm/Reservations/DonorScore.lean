import Reservations.DonorTickets

/-! # The separate path maximum bounds in §13

The middle edge separates a word into two pieces each containing
one or two owners. A score bounds each possible piece. The outer
edge bound first includes the cost of the outer vertex, and then the
turn bound adds the cost of the vertex at the middle edge.
-/
namespace Reservations.DonorTickets.Score

def limit (I : Bool) (k w : Nat) : Nat :=
  match I,k,w with
  | false,2,2 => 3698 | false,2,3 => 5456 | false,2,4 => 7578
  | false,3,3 => 5762 | false,3,4 => 7888 | false,3,5 => 10130 | false,3,6 => 12202
  | false,4,4 => 7826 | false,4,5 => 9970 | false,4,6 => 12672 | false,4,7 => 14778
  | false,4,8 => 16852
  | true,2,2 => 3910 | true,2,3 => 5490 | true,2,4 => 7436
  | true,3,3 => 6079 | true,3,4 => 8070 | true,3,5 => 10045 | true,3,6 => 12012
  | true,4,4 => 8177 | true,4,5 => 10184 | true,4,6 => 12647 | true,4,7 => 14622
  | true,4,8 => 16486
  | _,_,_ => 0

structure Side where
  port : Port
  stop : Pair
  in1 : Pair
  in2 : Pair
  out1 : Pair
  out2 : Pair

/-- The first argument after the port is the number of copies
selected at the distant endpoint. -/
def Side.into (p : Side) (a b : Nat) :=
  (if a == 1 then p.in1 else p.in2).atWeight b
def Side.outer (p : Side) (a b : Nat) :=
  (if a == 1 then p.out1 else p.out2).atWeight b

def both (f : Nat → Nat → Bool) := f 1 1 && f 1 2 && f 2 1 && f 2 2

def checkAt (I : Bool) (p q : Side) (m a b : Nat) : Bool :=
  let e := a*b*m
  decide (2*p.stop.atWeight a + e ≤ 2*q.into a b) &&
  decide (2*(p.stop.atWeight a + q.stop.atWeight b) + e ≤ 2*limit I 2 (a+b)) &&
  decide (2*(p.outer 1 a + q.stop.atWeight b) + e ≤ 2*limit I 3 (1+a+b)) &&
  decide (2*(p.outer 2 a + q.stop.atWeight b) + e ≤ 2*limit I 3 (2+a+b)) &&
  both fun u v =>
    decide (2*(p.outer u a + q.outer v b) + e ≤ 2*limit I 4 (u+a+b+v))

def boundary (I : Bool) (p q : Side) : Bool :=
  !p.port.compatible q.port ||
  both (checkAt I p q (Port.net I p.port q.port))

def Borders (I : Bool) (p q : List Side) :=
  ∀ x ∈ p, ∀ y ∈ q, boundary I x y = true

theorem verify (I : Bool) (p q : List Side)
    (h : (p.all fun x => q.all (boundary I x)) = true) : Borders I p q := by
  simpa only [Borders,List.all_eq_true] using h

theorem join (I : Bool) {p q t : List Side} (a : Borders I p t) (b : Borders I q t) :
    Borders I (p ++ q) t := by
  intro v h
  rcases List.mem_append.mp h with h|h
  · exact a v h
  · exact b v h

structure Pick where
  group : Nat
  side : Side

structure Record where
  cost : Pair
  ports : List Pick

def record (ps : List Side) (r : RawRow) : Record :=
  ⟨r.cost, r.choices.filterMap fun v => (ps[v.2]?).map (fun p => ⟨v.1,p⟩)⟩

def catalog (ps : List Side) (raw : List RawRow) := raw.map (record ps)

def valid (r : Record) :=
  r.ports.all fun p =>
    decide (r.cost.one ≤ p.side.stop.one) &&
    decide (r.cost.two ≤ p.side.stop.two) &&
    r.ports.all fun q => p.group == q.group ||
      ((p.side.port.role != .P || q.side.port.role != .P) &&
        both fun a b => decide (p.side.into a b + r.cost.atWeight b ≤ q.side.outer a b))

def Interior (ps : List Side) (raw : List RawRow) :=
  ((catalog ps raw).all valid) = true

theorem concat {ps : List Side} {a b : List RawRow} (x : Interior ps a) (y : Interior ps b) :
    Interior ps (a ++ b) := by
  unfold Interior catalog at *
  simp only [List.map_append,List.all_append,x,y,Bool.and_self]

theorem mem {ps : List Side} {raw : List RawRow} {r : Record} {q : Pick}
    (hr : r ∈ catalog ps raw) (hq : q ∈ r.ports) : q.side ∈ ps := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨⟨b,n⟩,_,h⟩ := List.mem_filterMap.mp hq
  obtain ⟨p,t,rfl⟩ := Option.map_eq_some_iff.mp h
  exact List.mem_of_getElem? t

end Reservations.DonorTickets.Score
