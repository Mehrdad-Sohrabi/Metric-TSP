import Reservations.ZeroNextRComplete
import Reservations.QGeneralFlow
/-! # §13. Exact common-panel counts with a second representation -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
  RSingle SharedBits PartnerCharge
set_option maxHeartbeats 5200000
set_option maxRecDepth 25000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {M : J → Menu (A:=A)}
    {p : D.SinglePair j} {q : D.SinglePair k} {B : RowPair D (row p)}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b)

def panel (B : RowPair D (row p)) (up : Bool) : SharedBits.Event J A := fun x s =>
  x (D.value p.k p.c) = x (D.value p.i p.b) ∧
  grid up (observe (OneLow.basis B) x) (x (D.mark B.u)) (x (D.value B.u B.a))
    (OneHigh.read B s) = 1

def tariff : HighExact.Form → Bool → ℕ
  | .free => fun _ => 896
  | .d0101 => fun _ => 1024
  | .d0110 => fun up => if up then 1152 else 1024
  | .d0111 => fun up => if up then 768 else 1024
  | .d1001 => fun _ => 1152
  | .d1011 => fun up => if up then 896 else 1152
  | .d1101 => fun _ => 768
  | .d1110 => fun up => if up then 896 else 768
  | .d1111 => fun up => if up then 1024 else 768

def fits (B : RowPair D (row p)) (r : HighExact.Form) :=
  if r = .free then D.Fresh (adjoin (D.mark B.u) (OneLow.basis B))
  else D.mark B.u = combination (OneLow.basis B) r.bits

def dependent (r : HighExact.Form) (up : Bool) :=
  let w := r.bits
  32 * ∑ y : Option (Fin 4) → F, ∑ t : Signs, grid up (y ∘ some)
    (lin (w 0) (w 1) (w 2) (w 3) (y ∘ some)) (y Option.none) t

set_option maxHeartbeats 35000000 in
theorem dep (r : HighExact.Form) (up : Bool) (ne : r ≠ .free) :
    dependent r up = tariff r up := by
  cases r <;> cases up <;> first | contradiction | decide +kernel

theorem injective (lt : D.ht p.i < D.ht B.u) (ht : D.ht B.u < D.ht p.k)
    (ne : B.t ≠ p.i) : Function.Injective (ids B) := by
  have a := B.lt
  have b : D.ht B.t ≠ D.ht p.i := fun e => ne (D.inj e)
  intro i j he
  have e := congrArg D.ht he
  fin_cases i <;> fin_cases j <;> simp [ids] at e ⊢ <;> omega

theorem choose (hh : D.Distinct) (lt : D.ht p.i < D.ht B.u) (ne : B.t ≠ p.i) :
    ∃ r : HighExact.Form, fits B r := by
  have fr : D.Fresh (OneLow.basis B) := D.pair_fresh hh ne.symm _ _
  rcases span_or_fresh fr (D.mark_below B.u) with ⟨w,h⟩|f
  swap
  · exact ⟨.free,by simpa only [fits,↓reduceIte]⟩
  obtain ⟨a,b⟩ := OneLow.projections B hh lt w h
  rcases HighExact.forms w a b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have eq : D.mark B.u = D.value p.i p.b + D.value B.t B.b := by
      simpa [combination,OneLow.basis,pairRows,Fin.sum_univ_succ] using h
    have u : D.mark p.k = D.value B.u (!B.a) := by
      rw [←D.mark_partner,eq]
      have z := cancel_right (show D.value B.u B.a + D.value B.t B.b =
          D.mark p.k + D.value p.i p.b from B.eq.symm)
      rw [←z]
      ac_rfl
    exact (hh.sep _ _ _ u).elim
  · exact ⟨.d1110, by simpa only [fits,reduceCtorEq,↓reduceIte] using h⟩
  · exact ⟨.d0101, by simpa only [fits,reduceCtorEq,↓reduceIte] using h⟩
  · exact ⟨.d0110, by simpa only [fits,reduceCtorEq,↓reduceIte] using h⟩
  · exact ⟨.d0111, by simpa only [fits,reduceCtorEq,↓reduceIte] using h⟩
  · exact ⟨.d1001, by simpa only [fits,reduceCtorEq,↓reduceIte] using h⟩
  · exact ⟨.d1011, by simpa only [fits,reduceCtorEq,↓reduceIte] using h⟩
  · exact ⟨.d1101, by simpa only [fits,reduceCtorEq,↓reduceIte] using h⟩
  · exact ⟨.d1111, by simpa only [fits,reduceCtorEq,↓reduceIte] using h⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble.choose
