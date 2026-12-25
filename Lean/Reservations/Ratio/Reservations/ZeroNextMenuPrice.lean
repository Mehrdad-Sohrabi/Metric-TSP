import Reservations.ZeroNextMenuBound
/-! # §13. Pricing the physically selected single low record -/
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

structure Codes (q : D.SinglePair j) (x : Index.Label) (n : ℕ) : Prop where
  col : x.col = EmptyRow.col q
  cat : 0 = category q
  off : x.off = offset q
  deb : debit q = x.deb
  name : designation q = x.designation
  source : base q n = n - debit q - x.source

def data (q : D.SinglePair j) (r : Form) : Index.Label :=
  ⟨r,EmptyRow.col q,decide (D.Represented (D.mark q.i))⟩

theorem codes (r : Form) (rep : D.Represented (row q)) (lo : low q) (no : ¬paired q)
    (once : ¬ twice D (row q)) (n : ℕ) :
    Codes q (data q r) n := by
  unfold low at lo
  by_cases t : D.Represented (D.mark q.k) <;> by_cases f : D.Represented (D.mark q.i) <;>
    constructor <;> norm_num [data,low,high,lo,lo.not_gt,lo.ne,lo.ne',lo.le,t,f,Index.Label.off,
      EmptyRow.col,category,rep,offset,Index.Label.deb,debit,designation,no,base,sourceTarget,targets,
      Index.Label.designation,Index.Label.source,once]
  split <;> norm_num [targets]

theorem bill {s : Index} {n : ℕ} {o : Bool} (a : Codes q s.label n) (cap : n ≤ s.label.form.cap o) :
    Affordable q n (s.sheet o).record := by
  obtain ⟨u,v⟩ := Index.charges s o
  have t : (n:ℝ) ≤ s.label.form.cap o := by exact_mod_cast cap
  have x : (s.label.form.cap o:ℝ) + 443 ≤
      (s.sheet o).record.cost.one + (s.label.source:ℝ) + s.label.designation := by exact_mod_cast u
  have y : 2 * (s.label.form.cap o:ℝ) ≤
      (s.sheet o).record.cost.two + 2 * ((s.label.source:ℝ) + s.label.deb) := by exact_mod_cast v
  unfold Affordable
  rw [a.source,TwoFlows.rho,a.deb,a.name]
  constructor <;> linarith only [t,x,y]

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne

#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne.codes
