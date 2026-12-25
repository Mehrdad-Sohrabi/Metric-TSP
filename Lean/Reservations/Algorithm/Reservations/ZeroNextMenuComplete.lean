import Reservations.ZeroNextMenuMatch
/-! # §13. Realizing low unpaired single representations with their Q prices -/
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

theorem rated {s : Index} {r : Form} (hh : D.Distinct) (lab : s.label = data q r)
    (rel : r.fits B) : QSingle.Rated q ((s.sheet (decide (owned q))).plan q).menu := by
  refine ⟨B,r.charge,?_,?_⟩
  · unfold Form.fits at rel
    split at rel
    next eq => subst r;exact .inr ⟨rel,rfl⟩
    exact .inl ⟨r.bits,rel,rfl⟩
  intro i b mark vis
  have own : owned q := ⟨i,mark.symm⟩
  let e : Entry q := ⟨i,i,b,!b,mark.trans (by rw [add_comm,D.partner]),vis⟩
  rw [decide_eq_true own,show ((s.sheet true).plan q).menu.pick (D.value i b) =
    (s.sheet true).chosen e from Plan.pick _ hh e,SingleSheet.chosen,ite_eq_left (show e.i = e.t from rfl)]
  have h := Index.overlap_price s
  rw [lab] at h
  exact h

theorem realize (reg : D.Regular) (hh : D.Distinct) (hz : Z j = .single q)
    (rep : D.Represented (row q)) (lo : low q) (no : ¬paired q) (once : ¬twice D (row q))
    (pick : Pick Z q (raw j)) :
    ∃ m, Realizes q (Paired.current Z raw q) m ∧ QSingle.Rated q m := by
  obtain ⟨u,t,a,b,l,e⟩ := id rep
  let B : RowPair D (row q) := ⟨u,t,a,b,l,e⟩
  have top : D.Top (D.height (D.mark q.k)) (row q) :=
    top_add_below (D.height_top reg (hh.nz q.k)) (below_of_top_lt (D.top q.i q.b) lo)
  have lt : D.ht q.i < D.ht B.u := lo.trans_eq (D.unique_top top (D.repr_top _ _ B.lt B.eq))
  obtain ⟨r,rel⟩ := select B hh lt no
  let s := Index.of r (EmptyRow.col q) (decide (D.Represented (D.mark q.i)))
  have lab : s.label = data q r := Index.of_label r _ _ (fun h => decide_eq_false (blocked hh lt no rel h))
  have info : Codes q s.label (Paired.current Z raw q) := lab.symm ▸ codes r rep lo no once _
  have form : s.label.form = r := congrArg Index.Label.form lab
  have cap : Paired.current Z raw q ≤ s.label.form.cap (decide (owned q)) := by
    rw [form]
    exact actual_cap reg hh lt no once hz rel rep lo pick
  have a := accepts hh lt no once rep info form rel
  have mem := Index.member s (decide (owned q))
  rw [info.col] at mem
  exact ⟨_,(a.valid hh once mem (bill info cap)).realizes hh,rated hh lab rel⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne

#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne.realize
