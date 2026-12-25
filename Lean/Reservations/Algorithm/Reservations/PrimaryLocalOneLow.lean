import Reservations.PrimaryLocalSingleHigh
/-!
# Low unpaired single records in §13

Only J needs a dependence test once both disjoint slot planes
are fixed. The 1792 upper bound holds before the optional rule 2
reductions. A count above 1712 pinpoints two possible relations.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.OneLow
open Finset Parity Classical LocalBits UpperPanel OneHigh
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family} {R : Type}
    (B : RowPair D (row q)) (reg : D.Regular) (hh : D.Distinct)
    (lt : D.ht q.i < D.ht B.u) (no : ¬paired q) (once : ¬twice D (row q)) (hz : Z j = .single q)

def event (z : Bits) (v : F) (s : Signs) : ℕ :=
  if OneHigh.pass (z 0+z 2) v (z 2) (z 3) (z 1) (s 0) (s 1) (s 2) (s 3) then 1 else 0

def tallyAt (a b c d : F) := 32 * ∑ z : Bits, ∑ s, event z (lin a b c d z) s
def freeTotal := 16 * ∑ z : Option (Fin 4) → F, ∑ s, event (z ∘ some) (z none) s

theorem table : ∀ a b c d : F,
    (a ≠ 0 ∨ b ≠ 0) → (c ≠ 0 ∨ d ≠ 0) →
    tallyAt a b c d ≤ 1792 ∧ (1712 < tallyAt a b c d →
      a = 1 ∧ d = 1 ∧ (b = 1 ∧ c = 0 ∨ b = 0 ∧ c = 1)) := by
  decide +kernel
theorem free_eq : freeTotal = 1600 := by decide +kernel

def basis := D.pairRows q.i B.t q.b B.b
def panel : LowPanel q := ⟨B.u,B.t,B.a,B.b,B.lt,lt,B.eq,no⟩

include lt in
theorem basis_low : ∀ i, D.Below (D.ht B.u) (basis B i) :=
  D.pair_lower _ _ lt B.lt
include hh lt no in
theorem basis_indep : D.Fresh (basis B) :=
  D.pair_fresh hh ((panel B lt no).distinct hh).symm _ _

include hh lt no in
theorem orient_indep : Function.Injective (ids B) := by
  have h : D.ht B.u < D.ht q.k := (panel B lt no).ki
  have a := B.lt
  have b : D.ht B.t ≠ D.ht q.i := fun e => (panel B lt no).distinct hh (D.inj e)
  intro i j he
  have e := congrArg D.ht he
  fin_cases i <;> fin_cases j <;> simp [ids] at e ⊢ <;> omega

theorem two_planes (w : Bits) (x : Mask A) :
    x (combination (basis B) w) = lin (w 0) (w 1) (w 2) (w 3) (observe (basis B) x) := by
  simp [combination,Fin.sum_univ_succ,map_smul,lin,observe,add_assoc]

include hh lt in
theorem projections (w : Bits) (e : D.mark B.u = combination (basis B) w) :
    (w 0 ≠ 0 ∨ w 1 ≠ 0) ∧ (w 2 ≠ 0 ∨ w 3 ≠ 0) := by
  change D.mark B.u = ∑ i, w i • D.pairRows q.i B.t q.b B.b i at e
  simp [pairRows,Fin.sum_univ_succ] at e
  have nz := hh.nz B.u
  have nt : D.mark B.u ≠ D.mark B.t := fun h => D.ht_ne B.lt (hh.inj h)
  have ni : D.mark B.u ≠ D.mark q.i := fun h => D.ht_ne lt (hh.inj h)
  constructor
  · by_contra! off
    rcases binary (w 2) with a|a <;> rcases binary (w 3) with b|b <;>
      simp [off.1,off.2,a,b,D.mark_partner] at e <;>
      first | exact nz e | exact nt e | exact hh.sep _ _ _ e
  by_contra! off
  rcases binary (w 0) with a|a <;> rcases binary (w 1) with b|b <;>
    simp [off.1,off.2,a,b,D.mark_partner] at e <;>
    first | exact nz e | exact ni e | exact hh.sep _ _ _ e

#print axioms table
#print axioms projections
end Reservations.Selection.System.Transfer.OneLow
