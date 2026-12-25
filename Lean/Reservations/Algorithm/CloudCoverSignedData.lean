import CloudCoverReduced
import CloudCoverDecode
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Input and output of the signed join. Each row has a unique
occurrence index, an ordered endpoint pair and a rational coefficient.
The zero coefficient is kept, because it may support parity. -/
namespace Reservations.Paper.SignedJoin
open Finset TSPGap DirectedLP
set_option maxHeartbeats 1450000
set_option maxRecDepth 7300

abbrev Item := ℕ × Pair × ℚ
abbrev Instance := ℕ × List Item
abbrev SimpleInput := MatrixInput × Edges
abbrev JoinSolver := SimpleInput → Edges

def magnitude (r : Item) : ℚ := if 0 < r.2.2 then r.2.2 else 0 - r.2.2

def positive (r : Item) := decide (0 < r.2.2)

def leg (n : ℕ) (b : Bool) (r : Item) : Pair :=
  (if b then r.2.1.2 else r.2.1.1, n+r.1)

def samePair (p q : Pair) := (p == q) || (p == (q.2,q.1))

def lookup (p : Instance) (e : Pair) : ℚ :=
  if p.2.any (fun r => samePair e (leg p.1 false r) || samePair e (leg p.1 true r)) then
    (p.2.map fun r => if samePair e (leg p.1 false r) then magnitude r else 0).sum
  else 1 + (p.2.map magnitude).sum

def request (p : Instance) : SimpleInput :=
  let n := p.1 + p.2.length
  let b := p.2.filter positive
  ((n,(Flex.indices n).map (lookup p)),b.map (leg p.1 false) ++ b.map (leg p.1 true))

def revised (n : ℕ) (J : Edges) (r : Item) :=
  positive r ^^ J.any (samePair (leg n false r))

def select (solve : JoinSolver) (p : Instance) :=
  (p.2.filter (revised p.1 (solve (request p)))).map Prod.fst

noncomputable section
open scoped Classical

def Solves (solve : JoinSolver) : Prop :=
  ∀ {N : ℕ} (c : Prices N) (D : Finset (Sym2 (Fin N))) (L : Edges),
    (∀ e, 0 ≤ c e) → (∀ e ∈ D, ¬e.IsDiag) → Represents L D.val →
    ∃ J, Best (realCost c) D J ∧ Represents (solve (input c,L)) J.val

theorem samePair_iff (p q : Pair) :
    samePair p q = true ↔ s(p.1,p.2) = s(q.1,q.2) := by
  simp [samePair,Prod.ext_iff,Sym2.eq_iff]

theorem reversed_eq (a b : ℕ) (p : Pair) :
    samePair (a,b) p = samePair (b,a) p := by
  apply Bool.eq_iff_iff.mpr
  rw [samePair_iff,samePair_iff]
  exact Iff.of_eq (congrArg (fun e => e = s(p.1,p.2)) Sym2.eq_swap)

theorem lookup_swap (p : Instance) (a b : ℕ) :
    lookup p (a,b) = lookup p (b,a) := by
  unfold lookup
  have eq : (fun q => samePair (a,b) q) = (fun q => samePair (b,a) q) :=
    funext (reversed_eq a b)
  have hh : samePair (a,b) = samePair (b,a) := eq
  rw [hh]

def weights (N : ℕ) (p : Instance) : Prices N :=
  Sym2.lift ⟨fun a b => lookup p (a.val,b.val),fun a b => lookup_swap p _ _⟩

theorem request_price (p : Instance) :
    (request p).1 = input (weights (p.1+p.2.length) p) := by
  let n := p.1 + p.2.length
  have h : (List.finRange n).map Fin.val = List.range n := List.map_coe_finRange_eq_range
  change (n,(Flex.indices n).map (lookup p)) = (n,table (weights n p))
  unfold table Flex.indices
  rw [← h,List.flatMap_map,List.map_flatMap]
  simp only [List.map_map,Function.comp_def]
  rfl

namespace Layout
variable {V E : Type} {G : MGraph V E} {n k : ℕ} (A : Layout G n k)

def item (d : E → ℚ) (e : E) : Item :=
  ((A.pos e).val,((A.box (A.src e)).val,(A.box (A.dst e)).val),d e)

theorem leg_names (d : E → ℚ) (b : Bool) (e : E) :
    Cable.Names (A.arm b e) (leg n b (A.item d e)) := by
  exact ⟨A.node (A.tip e b), A.mid e, rfl, by cases b <;> rfl⟩

theorem leg_eq (d : E → ℚ) (b : Bool) (e : E) (u v : Fin (n+k)) :
    samePair (u.val,v.val) (leg n b (A.item d e)) = true ↔ s(u,v) = A.arm b e := by
  obtain ⟨a,c,h,h'⟩ := A.leg_names d b e
  rw [h,h',samePair_iff,Sym2.eq_iff,Sym2.eq_iff]
  simp only [Fin.val_inj]

theorem mag_eq (d : E → ℚ) (e : E) :
    magnitude (A.item d e) = |d e| := by
  simp only [item,magnitude,zero_sub]
  by_cases h : 0 < d e
  · rw [if_pos h,abs_of_pos h]
  rw [if_neg h,abs_of_nonpos (le_of_not_gt h)]

end Layout
end
end Reservations.Paper.SignedJoin
#print axioms Reservations.Paper.SignedJoin.request_price
#print axioms Reservations.Paper.SignedJoin.Layout.leg_eq
