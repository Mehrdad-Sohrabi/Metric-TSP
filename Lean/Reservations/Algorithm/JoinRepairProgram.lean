import JoinBounds
import RecursiveTSP.Pricing
import Mathlib.Algebra.BigOperators.Fin

/-!
# Simultaneous replacement

Each test consists of a replacement edge and a list of forbidden labels.
Lists may overlap. The program charges each triggered test separately.
It restores two copies of the replacement edge when the join hits
a forbidden label, including any tests triggered by the same label.
-/

namespace Reservations.Price
open MetricTSP
abbrev Test := Prim.Pair × Edges
abbrev Tests := List Test
abbrev Request := List ℕ × Edges × Tests
abbrev Task := MatrixInput × Edges × Tests

def touches (v : ℕ) (e : Prim.Pair) := (e.1 == v || e.2 == v)
def oddAt (es : Edges) (v : ℕ) := ((es.filter (touches v)).length % 2 == 1)
def oddList (n : ℕ) (es : Edges) := (List.range n).filter (oddAt es)
def uses (bad : Edges) (e : Prim.Pair) := bad.contains e || bad.contains (e.2,e.1)
def charge (p : List ℕ) (e : Prim.Pair) (t : Test) :=
  if uses t.2 e then 2 * lookup p t.1 else 0
def changed (p : List ℕ) (ts : Tests) (e : Prim.Pair) :=
  lookup p e + (ts.map (charge p e)).sum
def priced (p : List ℕ) (ts : Tests) :=
  let n := Prim.cities p
  n :: (Prim.pairs n).map (changed p ts)
def chosen (p : Request) :=
  Join.solve (priced p.1 p.2.2) (oddList (Prim.cities p.1) p.2.1)
def hit (js : Edges) (t : Test) := !((js.filter (uses t.2)).isEmpty)
def restore (js : Edges) (ts : Tests) := (ts.filter (hit js)).map Prod.fst
def plan (p : Request) : Edges :=
  let js := chosen p
  let rs := restore js p.2.2
  p.2.1 ++ js ++ rs ++ rs
def solve (p : Task) := eulerShortcut p.1.1 (plan (normalize p.1,p.2))

variable {n m : ℕ}

/-- A semantic description of an indexed test list. Different indices
may have exactly the same replacement or exactly the same forbidden set. -/
structure Rules (n m : ℕ) where
  left : Fin m → Fin n
  right : Fin m → Fin n
  bad : Fin m → Edges

def Rules.label (r : Rules n m) (i : Fin m) := s(r.left i,r.right i)
def Rules.pair (r : Rules n m) (i : Fin m) := ((r.left i).val,(r.right i).val)
def Rules.item (r : Rules n m) (i : Fin m) : Test := (r.pair i, r.bad i)
def Rules.raw (r : Rules n m) := List.ofFn r.item
def Rules.B (r : Rules n m) (i : Fin m) : Prim.Links n :=
  Finset.univ.filter (fun e => Sym2.map Fin.val e ∈ (r.bad i).map Join.label)

def alter (c : Fin n → Fin n → ℕ) (r : Rules n m) (a b : Fin n) : ℕ :=
  c a b + ∑ i, if s(a,b) ∈ r.B i then 2 * c (r.left i) (r.right i) else 0

end Reservations.Price
