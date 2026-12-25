import Reservations.DonorNextExactCap

/-! # §13. Admissibility of the exact high sheet at its physical tariff -/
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

structure Codes (p : D.SinglePair j) (x : Index.Label) (n : ℕ) : Prop where
  col : x.col = EmptyRow.col p
  off : x.off = offset p
  deb : debit p = x.debit
  name : designation p = x.name
  source : base p n = n - debit p - x.source

def data (p : D.SinglePair j) (r : Form) : Index.Label :=
  ⟨r,EmptyRow.col p,offset p⟩

include hi

theorem codes (r : Form) (rep : D.Represented (row p)) (once : ¬ twice D (row p)) (n : ℕ) :
    Codes p (data p r) n := by
  have eq : D.height (D.mark p.k) = D.ht p.i := hi
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · by_cases yes : D.Represented (D.mark p.k) <;> by_cases lo : D.Represented (D.mark p.i) <;>
      by_cases sh : shortUpper p <;>
      norm_num [data,Index.Label.debit,debit,offset,rep,once,eq,yes,lo,sh,hi]
  · by_cases yes : D.Represented (D.mark p.k) <;>
      norm_num [data,Index.Label.name,designation,eq,yes,EmptyRow.col]
  by_cases yes : D.Represented (D.mark p.k) <;> by_cases lo : D.Represented (D.mark p.i) <;>
    by_cases sh : shortUpper p <;>
    norm_num [data,Index.Label.source,base,(cat_five rep).mpr hi,rep,once,sourceTarget,targets,
      eq,yes,lo,sh,EmptyRow.col,offset,hi]

include reg hh in
theorem exists_index (rel : r.fits B) : ∃ s : Index, s.label = data p r := by
  let u := EmptyRow.col p
  let l := decide (D.Represented (D.mark p.i))
  let sh := decide (shortUpper p)
  have h := Index.select_label r u l sh (fun e => decide_eq_false (blocked reg hh hi rel e))
  have tie : D.height (D.mark p.k) = D.ht p.i := hi
  have eq : offset p = if l then 130 else if u && sh then 52 else 0 := by
    by_cases yes : D.Represented (D.mark p.k) <;> by_cases lo : D.Represented (D.mark p.i) <;>
      by_cases t : shortUpper p <;> simp [offset,tie,hi,yes,lo,t,EmptyRow.col,u,l,sh]
  exact ⟨_,h.trans (by rw [data,eq])⟩

omit hi in
theorem bill {s : Index} {n : ℕ} {o : Bool} (a : Codes p s.label n) (cap : n ≤ s.label.form.cap o) :
    Affordable p n (s.sheet o).record := by
  obtain ⟨u,v⟩ := Index.charges s o
  have t : (n:ℝ) ≤ s.label.form.cap o := by exact_mod_cast cap
  have x : (s.label.form.cap o:ℝ) + 443 ≤
      (s.sheet o).record.cost.one + (s.label.source:ℝ) + s.label.name := by exact_mod_cast u
  have y : 2 * (s.label.form.cap o:ℝ) ≤
      (s.sheet o).record.cost.two + 2 * ((s.label.source:ℝ) + s.label.debit) := by exact_mod_cast v
  unfold Affordable
  rw [a.source,TwoFlows.rho,a.deb,a.name]
  constructor <;> linarith only [t,x,y]
end HighExact

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact.exists_index
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact.bill
