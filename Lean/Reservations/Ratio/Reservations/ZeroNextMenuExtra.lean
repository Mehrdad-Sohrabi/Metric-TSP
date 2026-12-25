import Reservations.ZeroNextMenuPlus
/-! # §13. The full nominal budget supported by the chosen low sheet -/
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

def ExactPlus (q : D.SinglePair j) (m : Menu (A:=A)) : Prop :=
  ∃ (B : RowPair D (row q)) (r : Form), r.fits B ∧
    ∀ n ≤ r.cap (decide (owned q)), Realizes q n m

theorem realize_extra (reg : D.Regular) (hh : D.Distinct) (hz : Z j = .single q)
    (rep : D.Represented (row q)) (lo : low q) (no : ¬paired q) (once : ¬twice D (row q))
    (pick : Pick Z q (raw j)) :
    ∃ m, Realizes q (Paired.current Z raw q) m ∧ QSingle.Rated q m ∧ Exact q m ∧ ExactPlus q m := by
  obtain ⟨u,t,a,b,l,e⟩ := id rep
  let B : RowPair D (row q) := ⟨u,t,a,b,l,e⟩
  have top := low_exact reg hh lo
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
  refine ⟨_,(a.valid hh once mem (bill info cap)).realizes hh,rated hh lab rel,
    ⟨s,_,B,by rw [form];exact rel,info.col,rfl⟩,B,r,rel,?_⟩
  intro n bound
  have ci : Codes q s.label n := lab.symm ▸ codes r rep lo no once _
  have upper : n ≤ s.label.form.cap (decide (owned q)) := by rw [form];exact bound
  exact (a.valid hh once mem (bill ci upper)).realizes hh
end Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne

#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne.realize_extra
