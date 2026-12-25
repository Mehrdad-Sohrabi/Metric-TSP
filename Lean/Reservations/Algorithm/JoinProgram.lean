import Parity

/-!
# A nonmetric join solver using one call to weighted matching

City v has a block of 2n+1 consecutive labels. Activate the first 2n,
and activate the last label precisely at terminals. Matching within
a block costs zero. Matching across two blocks costs the price of
their original edge. Keep one copy of each label of odd multiplicity.
-/

namespace Reservations.Join
open MetricTSP

def width (n : ℕ) := 2 * n + 1
def dim (n : ℕ) := n * width n

def active (n : ℕ) (O : List ℕ) (i : ℕ) : Bool :=
  decide (i % width n < 2 * n) || O.contains (i / width n)

def ports (n : ℕ) (O : List ℕ) := (List.range (dim n)).filter (active n O)

def project (n : ℕ) (e : Prim.Pair) : Prim.Pair := (e.1 / width n, e.2 / width n)

def entry (p : List ℕ) (e : Prim.Pair) : ℕ :=
  let b := project (Prim.cities p) e
  if b.1 = b.2 then 0 else lookup p b

def expand (p : List ℕ) : List ℕ :=
  let k := dim (Prim.cities p)
  k :: (Prim.pairs k).map (entry p)

def expandedMatch (p : List ℕ) (O : List ℕ) : Edges :=
  minMatching (expand p) (ports (Prim.cities p) O)

def same (n : ℕ) (e f : Prim.Pair) : Bool :=
  let b := project n f
  (b.1 == e.1 && b.2 == e.2) || (b.1 == e.2 && b.2 == e.1)

def keep (n : ℕ) (es : Edges) (e : Prim.Pair) : Bool :=
  ((es.filter (same n e)).length % 2 == 1)

def compress (n : ℕ) (es : Edges) := (edgePairs n).filter (keep n es)

def solve (p : List ℕ) (O : List ℕ) : Edges :=
  compress (Prim.cities p) (expandedMatch p O)

def rational (p : MatrixInput × List ℕ) : Edges :=
  solve (normalize p.1) p.2

end Reservations.Join
