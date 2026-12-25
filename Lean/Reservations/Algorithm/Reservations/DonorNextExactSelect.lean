import Reservations.DonorNextExactChecks

/-! # §13. Availability of all high physical mask forms -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


namespace HighExact
open LocalBits OneHigh UpperPanel
variable {B : RowPair D (row p)} {r : Form} (hi : high p)

theorem forms : ∀ w : Bits, (w 0 ≠ 0 ∨ w 1 ≠ 0) → (w 2 ≠ 0 ∨ w 3 ≠ 0) →
    w = ![1,0,1,0] ∨ w = Form.d1110.bits ∨
    w = Form.d0101.bits ∨ w = Form.d0110.bits ∨ w = Form.d0111.bits ∨
    w = Form.d1001.bits ∨ w = Form.d1011.bits ∨ w = Form.d1101.bits ∨ w = Form.d1111.bits := by
  decide +kernel

include reg hh hi

theorem projections (w : Bits) (e : D.mark p.i = combination (OneHigh.rows B) w) :
    (w 0 ≠ 0 ∨ w 1 ≠ 0) ∧ (w 2 ≠ 0 ∨ w 3 ≠ 0) := by
  change D.mark p.i = ∑ i, w i • D.pairRows B.u B.t B.a B.b i at e
  simp [pairRows,Fin.sum_univ_succ] at e
  have lt := OneHigh.lower B reg hh hi
  have nz := hh.nz p.i
  have nt : D.mark p.i ≠ D.mark B.t := fun h => D.ht_ne (B.lt.trans lt) (hh.inj h)
  have ni : D.mark p.i ≠ D.mark B.u := fun h => D.ht_ne lt (hh.inj h)
  constructor
  · by_contra! off
    rcases binary (w 2) with a|a <;> rcases binary (w 3) with b|b <;>
      simp [off.1,off.2,a,b,D.mark_partner] at e <;>
      first | exact nz e | exact nt e | exact hh.sep _ _ _ e
  by_contra! off
  rcases binary (w 0) with a|a <;> rcases binary (w 1) with b|b <;>
    simp [off.1,off.2,a,b,D.mark_partner] at e <;>
    first | exact nz e | exact ni e | exact hh.sep _ _ _ e

theorem select (B : RowPair D (row p)) : ∃ r : Form, r.fits B := by
  rcases span_or_fresh (OneHigh.independent B hh) (D.mark_below p.i) with ⟨w,h⟩|f
  swap
  · exact ⟨.free,by simpa only [Form.fits,↓reduceIte]⟩
  obtain ⟨a,b⟩ := projections reg hh hi w h
  rcases forms w a b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have eq : D.mark p.i = row p := by
      rw [B.eq]
      simpa [combination,OneHigh.rows,pairRows,Fin.sum_univ_succ] using h
    have e : D.mark p.i + D.value p.i p.b = D.mark p.k := cancel_right eq
    rw [add_comm,D.mark_partner] at e
    exact (hh.sep _ _ _ e.symm).elim
  · exact ⟨.d1110,by simpa only [Form.fits,reduceCtorEq,↓reduceIte]⟩
  · exact ⟨.d0101,by simpa only [Form.fits,reduceCtorEq,↓reduceIte]⟩
  · exact ⟨.d0110,by simpa only [Form.fits,reduceCtorEq,↓reduceIte]⟩
  · exact ⟨.d0111,by simpa only [Form.fits,reduceCtorEq,↓reduceIte]⟩
  · exact ⟨.d1001,by simpa only [Form.fits,reduceCtorEq,↓reduceIte]⟩
  · exact ⟨.d1011,by simpa only [Form.fits,reduceCtorEq,↓reduceIte]⟩
  · exact ⟨.d1101,by simpa only [Form.fits,reduceCtorEq,↓reduceIte]⟩
  · exact ⟨.d1111,by simpa only [Form.fits,reduceCtorEq,↓reduceIte]⟩

theorem blocked (rel : r.fits B) (block : r.extreme) : ¬D.Represented (D.mark p.k) := by
  intro yes
  have h : r ≠ .free := by rcases block with rfl|rfl <;> decide
  rw [Form.fits,ite_eq_right h] at rel
  have c := OneHigh.allowed B reg hh hi yes r.bits rel
  rw [(r.finite_count h).1] at c
  rcases block with rfl|rfl <;> exact (by decide : ¬1856 ≤ 1792) c

omit reg hh hi in
theorem Index.select_label (r : Form) (u l sh : Bool) (h : r.extreme → u = false) :
    let d := if l then 130 else if u && sh then 52 else 0
    (Index.select r u d).label = ⟨r,u,d⟩ := by
  cases r <;> cases u <;> cases l <;> cases sh <;>
    first | rfl | exact ((by decide : true ≠ false) (h (by simp [Form.extreme]))).elim

end HighExact

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact.select
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact.Index.select_label
