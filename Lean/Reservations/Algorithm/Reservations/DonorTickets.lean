import Std

/-!
# §13, finite state checks by splitting at the middle edge

For a subpath of at most four owners there is an edge with at most one
further edge on each side. A ticket states how much of an owner's
remaining capacity can be offered at a terminal, how much may be needed
opposite a terminal, and how much can still be offered in the middle.
The two coordinates refer to one and two selected state copies.
All amounts in the checks are integers, with the edge tests doubled.
-/
namespace Reservations.DonorTickets

structure Pair where
  one : Nat
  two : Nat
  deriving Repr

def Pair.atWeight (p : Pair) (w : Nat) := if w == 1 then p.one else p.two

structure Ticket where
  leaf : Pair
  need : Pair
  core : Pair
  deriving Repr

inductive Role where | P | Q | D | R deriving Repr, BEq, DecidableEq

/-- The two lists give a seven-bit histogram and the same histogram
viewed from the other owner. Absence of a histogram indicates a total
bound only. -/
structure Profile where
  counts : List Nat
  opposite : List Nat
  deriving Repr

def swap (j : Nat) :=
  ((j &&& 1) <<< 1) ||| ((j &&& 2) >>> 1) |||
  ((j &&& 4) <<< 1) ||| ((j &&& 8) >>> 1) |||
  (16 - (j &&& 16)) ||| ((j &&& 32) <<< 1) ||| ((j &&& 64) >>> 1)

def Profile.valid (p : Profile) : Bool :=
  if p.counts.isEmpty then p.opposite.isEmpty
  else p.counts.length == 128 && p.opposite.length == 128 &&
    (List.range 128).all fun j => p.opposite[j]? == p.counts[swap j]?

def overlap : List Nat → List Nat → Nat
  | a :: s, b :: t => min a b + overlap s t
  | _, _ => 0

/-- A port is a possible incidence, decorated with its capacity ticket. -/
structure Port where
  role : Role
  total : Nat
  highDouble : Bool
  profile : Profile
  represented : Bool
  cat : Nat
  reps : Nat
  offset : Nat
  lower : Bool
  coincidence : Bool
  alpha : Nat
  ticket : Ticket

namespace Port
def PQ (p q : Port) : Bool :=
  (p.cat != 2 || (q.reps == 1 && q.cat == 0 &&
    ((p.alpha == 160) == q.coincidence))) &&
  (p.cat != 0 || q.reps == 0 || q.cat == 5)

def oneR (p q : Port) : Bool :=
  (p.cat != 0 || p.lower == (q.cat == 5)) &&
  (p.reps != 2 || !p.lower || q.offset == 130) &&
  (q.cat != 5 || p.reps != 2 || q.offset == 130)

def compatible (p q : Port) : Bool :=
  p.represented == q.represented && !(p.highDouble && q.highDouble) &&
  match p.role, q.role with
  | .P, .Q => p.PQ q
  | .Q, .P => q.PQ p
  | .R, .R => p.oneR q && q.oneR p
  | .D, .D => p.cat == q.cat && p.offset == q.offset
  | _, _ => false

def weight (p q : Port) : Nat :=
  if p.profile.counts.isEmpty || q.profile.counts.isEmpty then min p.total q.total
  else overlap p.profile.counts q.profile.opposite

/-- Only P can claim a bonus. The higher-level implication reserves a
bonus at an incidence only when the owner's actual capacity includes it. -/
def credit (I : Bool) (p q : Port) : Nat :=
  if p.role == .P && q.role == .Q && p.cat == 1 && p.alpha == 128 && q.reps > 0 then
    if q.cat == 5 then 64 else if q.cat == 1 && !I then 48 else 0
  else 0

def net (I : Bool) (p q : Port) : Nat :=
  p.weight q - (credit I p q + credit I q p)

end Port

def covers (a b : Pair) (m : Nat) : Bool :=
  decide (m ≤ 2 * (a.one + b.one)) && decide (m ≤ a.one + b.two) &&
  decide (m ≤ a.two + b.one) && decide (2 * m ≤ a.two + b.two)

def edgeOK (I : Bool) (p q : Port) : Bool :=
  !p.compatible q || (
    covers p.ticket.leaf q.ticket.need (Port.net I p q) &&
    covers p.ticket.need q.ticket.leaf (Port.net I p q) &&
    covers p.ticket.core q.ticket.core (Port.net I p q))

structure Position where
  group : Nat
  port : Port

/-- `cost` is the vertex term for each state multiplicity before the
additional P credit is removed. Distinct groups may be used together. -/
structure Row where
  cost : Pair
  ports : List Position

def fits (cost a b : Pair) : Bool :=
  decide (cost.one + a.one + b.one ≤ 2112) &&
  decide (cost.two + a.two + b.two ≤ 4224)

def Row.valid (r : Row) : Bool :=
  r.ports.all fun p =>
    fits r.cost p.port.ticket.leaf ⟨0,0⟩ &&
    fits r.cost p.port.ticket.core ⟨0,0⟩ &&
    r.ports.all fun q => p.group == q.group ||
      fits r.cost p.port.ticket.need q.port.ticket.core

def validPorts (catalogue : List Port) (table : List Row) : Prop :=
  ∀ row ∈ table, ∀ v ∈ row.ports, v.port ∈ catalogue

def validEdges (I : Bool) (left right : List Port) : Prop :=
  ∀ p ∈ left, ∀ q ∈ right, edgeOK I p q = true

theorem edge_batch (I : Bool) (left right : List Port)
    (h : (left.all fun p => right.all (edgeOK I p)) = true) :
    validEdges I left right := by
  simpa only [validEdges,List.all_eq_true] using h

theorem edge_append (I : Bool) {a b c : List Port}
    (ha : validEdges I a c) (hb : validEdges I b c) :
    validEdges I (a ++ b) c := by
  intro p h
  rcases List.mem_append.mp h with h|h
  · exact ha p h
  · exact hb p h


/-- Extract the checked records from the displayed integers. -/
structure RawRow where
  cost : Pair
  choices : List (Nat × Nat)

def expandRow (ports : List Port) (r : RawRow) : Row :=
  ⟨r.cost, r.choices.filterMap fun v => (ports[v.2]?).map (fun p => ⟨v.1,p⟩)⟩

def expand (ports : List Port) (raw : List RawRow) := raw.map (expandRow ports)

theorem valid_expansion (ports : List Port) (raw : List RawRow) :
    validPorts ports (expand ports raw) := by
  intro r hr v hv
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨⟨b,n⟩,_,h⟩ := List.mem_filterMap.mp hv
  obtain ⟨p,t,rfl⟩ := Option.map_eq_some_iff.mp h
  exact List.mem_of_getElem? t

def RawRow.inRange (ports : List Port) (r : RawRow) :=
  r.choices.all fun p => decide (p.2 < ports.length)

structure Certified (I : Bool) (ports : List Port) (raw : List RawRow) : Prop where
  range : (raw.all (RawRow.inRange ports)) = true
  rows : ((expand ports raw).all Row.valid) = true
  profiles : (ports.all fun p => p.profile.valid) = true
  edges : validEdges I ports ports

end Reservations.DonorTickets
