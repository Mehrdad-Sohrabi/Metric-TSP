import Reservations.DonorAdvanceSkyArchive

/-! # §13. Match each high record's cost with its own source exceptions -/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel.Sky
open Finset Parity Classical LocalBits FixedShares FixedShares.PortLaw
  DonorTickets DonorGeometry SharedBits PartnerCharge
open Cover.CycleTree (Represents)
set_option maxHeartbeats 6500000
set_option maxRecDepth 18500
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k i : J} {b : Bool} {Z : D.Family}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    {P : ResidualPair D (row q)} {t : Option Shape} {raw : J → ℕ}
    (reg : D.Regular) (hh : D.Distinct)
open DoubleSheet

def discount : Mode → ℕ → ℕ
  | .bare, n => if n = 2016 then 608 else 560
  | .full, n => if n = 2016 ∨ n = 1952 then 672 else if n = 1984 then 656 else 624
  | .long, _ => 594
  | .short, n => if n = 2016 then 626 else 594
  | .both, _ => 628

def shift : Mode → ℕ
  | .bare => 74
  | .full => 186
  | .long | .short => 351
  | .both => 417

theorem expressions (g : Good q) (n : ℕ) :
    base q n = (n:ℝ) - discount (mode q) n ∧ TwoFlows.rho q = (shift (mode q) : ℝ) := by
  have eq : D.height (D.mark q.k) = D.ht q.i := g.1
  have tw := g.2.1
  have cat := (cat_five tw.repr).mpr g.1
  by_cases top : D.Represented (D.mark q.k)
  · by_cases mark : D.Represented (D.mark q.i)
    · norm_num [base,TwoFlows.rho,designation,debit,sourceTarget,eq,cat,tw.repr,
        tw,mark,top,mode,shift,discount,targets]
      ring
    by_cases sh : shortUpper q <;> by_cases opp : oppositeLow q <;> by_cases max : n = 2016 <;>
      norm_num [base,TwoFlows.rho,designation,debit,sourceTarget,eq,cat,tw.repr,
        tw,mark,top,mode,shift,discount,targets,sh,opp,max] <;> ring
  by_cases mark : D.Represented (D.mark q.i) <;>
    norm_num [base,TwoFlows.rho,designation,debit,sourceTarget,eq,cat,tw.repr,
      tw,mark,top,mode,shift,discount,targets] <;> split_ifs <;> norm_num [targets] <;> ring

theorem table_cost (t : Option Shape) (m : Mode) (off : t ≠ some .fu)
    (top : cap t = 2016 → m.form.info.col = true → m = .short) :
    cap t + shift m ≤ (sheet (kind t) m).record.cost.one + discount m (cap t) ∧
    2 * cap t ≤ (sheet (kind t) m).record.cost.two + 2 * discount m (cap t) := by
  cases t with
  | none => cases m <;> decide +kernel
  | some u =>
    cases u <;> cases m <;> first | contradiction | decide +kernel

include reg hh
theorem affordable (g : Good q) (fit : Fits P t)
    (tally : HighTally Z q (cap t)) :
    Affordable q (cap t) (sheet (kind t) (mode q)).record := by
  have top : cap t = 2016 → (mode q).form.info.col = true → mode q = .short := by
    intro h yes
    have u : D.Represented (D.mark q.k) := by
      by_contra off
      rw [mode,ite_eq_right off] at yes
      split at yes <;> contradiction
    obtain ⟨sh,no⟩ := extreme_short reg hh g.2.1 g.1 u tally h
    rw [mode,ite_eq_left u,ite_eq_right no,ite_eq_left sh]
  obtain ⟨a,b⟩ := table_cost t (mode q) (not_fu g fit) top
  obtain ⟨c,d⟩ := expressions g (cap t)
  unfold Affordable
  rw [c,d]
  constructor
  · have a' := Nat.cast_le (α:=ℝ) |>.mpr a
    push_cast at a'
    linarith only [a']
  have b' := Nat.cast_le (α:=ℝ) |>.mpr b
  push_cast at b'
  linarith only [b']

end Reservations.Selection.System.Transfer.UpperPanel.Sky
#print axioms Reservations.Selection.System.Transfer.UpperPanel.Sky.affordable
