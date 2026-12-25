import Reservations.ZeroNextMenuForm
/-!
# §13. Identifying the physical low form and its coincidence bit
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
set_option maxHeartbeats 4300000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {q : D.SinglePair j} {B : RowPair D (row q)}
    (reg : D.Regular) (hh : D.Distinct)


theorem forms : ∀ w : Bits, (w 0 ≠ 0 ∨ w 1 ≠ 0) → (w 2 ≠ 0 ∨ w 3 ≠ 0) →
    w = ![1,0,1,0] ∨ w = ![1,1,1,0] ∨
    w = Form.d0101.bits ∨ w = Form.d0110.bits ∨ w = Form.d0111.bits ∨
    w = Form.d1001.bits ∨ w = Form.d1011.bits ∨ w = Form.d1101.bits ∨ w = Form.d1111.bits := by
  decide +kernel

theorem select (B : RowPair D (row q)) (hh : D.Distinct)
    (lt : D.ht q.i < D.ht B.u) (no : ¬paired q) :
    ∃ r : Form, r.fits B := by
  rcases span_or_fresh (OneLow.basis_indep B hh lt no) (D.mark_below B.u) with ⟨w,h⟩|f
  swap
  · exact ⟨.free,by simpa only [Form.fits,↓reduceIte]⟩
  obtain ⟨a,b⟩ := OneLow.projections B hh lt w h
  rcases forms w a b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have eq : D.mark B.u = D.value q.i q.b + D.value B.t B.b := by
      simpa [combination,OneLow.basis,pairRows,Fin.sum_univ_succ] using h
    have t : D.mark q.k = D.value B.u (!B.a) +
        (D.value B.t B.b + D.mark B.u + D.value q.i q.b) := (OneLow.panel B lt no).complement
    have cancel : D.value B.t B.b + D.mark B.u + D.value q.i q.b = 0 := by
      rw [eq,add_left_comm (D.value B.t B.b),double_zero,add_zero,double_zero]
    rw [cancel,add_zero] at t
    exact (hh.sep _ _ _ t).elim
  · have eq : D.mark B.u = D.value q.i q.b + (D.mark q.i + D.value B.t B.b) := by
      simpa [combination,OneLow.basis,pairRows,Fin.sum_univ_succ] using h
    have t : D.mark q.k = D.value B.u (!B.a) +
        (D.value B.t B.b + D.mark B.u + D.value q.i q.b) := (OneLow.panel B lt no).complement
    apply no.elim
    refine ⟨B.u,!B.a,?_⟩
    have cancel : D.value B.t B.b + D.mark B.u + D.value q.i q.b = D.mark q.i := by
      rw [eq]
      calc
        _ = D.mark q.i + ((D.value q.i q.b + D.value q.i q.b) +
          (D.value B.t B.b + D.value B.t B.b)) := by ac_rfl
        _ = _ := by rw [double_zero,double_zero,add_zero,add_zero]
    rw [t,cancel,add_assoc,double_zero,add_zero]
  · exact ⟨.d0101,by simpa only [Form.fits,reduceCtorEq,↓reduceIte]⟩
  · exact ⟨.d0110,by simpa only [Form.fits,reduceCtorEq,↓reduceIte]⟩
  · exact ⟨.d0111,by simpa only [Form.fits,reduceCtorEq,↓reduceIte]⟩
  · exact ⟨.d1001,by simpa only [Form.fits,reduceCtorEq,↓reduceIte]⟩
  · exact ⟨.d1011,by simpa only [Form.fits,reduceCtorEq,↓reduceIte]⟩
  · exact ⟨.d1101,by simpa only [Form.fits,reduceCtorEq,↓reduceIte]⟩
  · exact ⟨.d1111,by simpa only [Form.fits,reduceCtorEq,↓reduceIte]⟩

theorem coin_vector (B : RowPair D (row q)) :
    combination (OneLow.basis B) Form.d1001.bits = D.value q.i q.b + D.mark B.t := by
  simp [Form.bits,combination,OneLow.basis,pairRows,Fin.sum_univ_succ]

theorem coin_read (hh : D.Distinct) (lt : D.ht q.i < D.ht B.u) (no : ¬paired q)
    (once : ¬twice D (row q)) {r : Form} (rel : r.fits B) :
    r.coin = decide (coincidence q) := by
  rw [Form.coin,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro rfl
    refine ⟨B,?_⟩
    have e : D.mark B.u = combination (OneLow.basis B) Form.d1001.bits := by
      simpa only [Form.fits,reduceCtorEq,↓reduceIte] using rel
    rw [e,coin_vector,←add_assoc,double_zero,zero_add]
  rintro ⟨C,e⟩
  rw [C.unique_single hh once B] at e
  have h : D.mark B.u = combination (OneLow.basis B) Form.d1001.bits := by
    rw [coin_vector,←e,←add_assoc,double_zero,zero_add]
  unfold Form.fits at rel
  split at rel
  · let w : Option (Fin 4) → F := fun i => i.elim 1 Form.d1001.bits
    have zero : combination (adjoin (D.mark B.u) (OneLow.basis B)) w = 0 := by
      change (∑ i,w i • adjoin (D.mark B.u) (OneLow.basis B) i) = 0
      rw [Fintype.sum_option]
      change 1 • D.mark B.u + combination (OneLow.basis B) Form.d1001.bits = 0
      rw [one_smul,←h,double_zero]
    have f : w = 0 := rel.inj (zero.trans (map_zero _).symm)
    exact (one_ne_zero (congrFun f none)).elim
  exact Form.unique_coin r ((OneLow.basis_indep B hh lt no).inj (rel.symm.trans h))

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne

#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne.coin_read
