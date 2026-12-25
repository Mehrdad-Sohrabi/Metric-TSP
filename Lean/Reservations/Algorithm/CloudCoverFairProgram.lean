import CloudCoverFairDepends
import CloudCoverJoinFirst
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Literal input lists for the first signed comparison.
Each owner stores the absolute coordinate of its designation bit,
the mark coefficient, and its two ordinary rows. Only coefficients
of these rows and marks are used in selecting the two masks. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1400000
set_option maxRecDepth 8200

abbrev Row := ℕ × Bits × ℚ
abbrev Owner := (ℕ × ℚ) × Row × Row
abbrev Link := (ℕ × Pair) × Row
abbrev Book := (ℕ × ℕ) × (List Row × List Owner) × List Link

def forms (p : Book) := p.2.1.1.map (fun i => i.2.1) ++ p.2.1.2.map (fun j => [j.1.1])

def markedOn (n : ℕ) (v : Bits) (a : Owner) :=
  eval n v a.2.1.2.1 ^^ eval n v a.2.2.2.1

def designated (b : Bool) (v : Bits) (a : Owner) :=
  if v.contains a.1.1 == b then a.2.1.1 else a.2.2.1

def addition (b : Bool) (n : ℕ) (v : Bits) (r : Row) (a : Owner) : ℚ :=
  if designated b v a == r.1 then (if markedOn n v a then 0 else a.1.2) else 0

def amount (p : Book) (v : Bits) (r : Row) :=
  (if eval p.1.1 v r.2.1 then 0 else r.2.2) +
    (p.2.1.2.map (addition true p.1.1 v r)).sum -
    (p.2.1.2.map (addition false p.1.1 v r)).sum

def items (p : Book) (v : Bits) : List Item :=
  p.2.2.map fun a => (a.1.1,a.1.2,amount p v a.2)

def valueAt (p : Book) (v picked : Bits) (r : Row) : Bool :=
  if p.2.2.any (fun a => a.2.1 == r.1) then
    p.2.2.any (fun a => (a.2.1 == r.1) && picked.contains a.1.1)
  else decide (0 < amount p v r)

def indicated (p : Book) (v picked : Bits) (mix : Bool) : Bits :=
  (p.2.1.1.filter fun r => valueAt p v picked r ^^ (mix && eval p.1.1 v r.2.1)).map Prod.fst

def pair (solve : JoinSolver) (p : Book) (v : Bits) : Rows :=
  let z := select solve (p.1.2,items p v)
  [indicated p v z false,indicated p v z true]

def trials (solve : JoinSolver) (k : ℕ) (p : Book) :=
  (sample p.1.1 (forms p) k).flatMap (pair solve p)

noncomputable section
open scoped Classical

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

structure Reads (p : Book) (D : System I J A) (e : J ≃ Fin m) (B : Layout G n l) (edge : E ↪ I)
    (w : I → ℝ) (r : J → ℝ) (row : I → Row) (own : J → Owner) : Prop where
  width : p.1.1 = D.n+m
  size : p.1.2 = n
  rows : Lists p.2.1.1 row
  owners : Lists p.2.1.2 own
  links : Lists p.2.2 (fun a => (((B.pos a).val,((B.box (B.src a)).val,(B.box (B.dst a)).val)),row (edge a)))
  unique : Function.Injective fun i => (row i).1
  form : ∀ i, (row i).2.1 = query D i
  weight : ∀ i, ((row i).2.2:ℝ) = w i
  coin : ∀ j, (own j).1.1 = D.n+(e j).val
  mark : ∀ j, ((own j).1.2:ℝ) = r j
  left : ∀ j, (own j).2.1 = row (D.p j)
  right : ∀ j, (own j).2.2 = row (D.v j)

namespace Reads
variable (h : Reads p D e B edge w r row own)
include h

theorem queries : ListsQueries D e (forms p) := by
  constructor
  · intro i
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨row i,
      h.rows.mem_iff.mpr (List.mem_map.mpr ⟨i,by simp,rfl⟩),h.form i⟩))
  intro j
  exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨own j,
    h.owners.mem_iff.mpr (List.mem_map.mpr ⟨j,by simp,rfl⟩),congrArg (fun a => [a]) (h.coin j)⟩))

theorem signed_items (v : Bits) :
    Lists (items p v) (B.item (fun a => amount p v (row (edge a)))) :=
  h.links.map (fun a => (a.1.1,a.1.2,amount p v a.2))

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.signed_items
