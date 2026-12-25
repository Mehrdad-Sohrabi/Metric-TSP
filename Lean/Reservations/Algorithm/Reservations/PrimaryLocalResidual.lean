import Reservations.PrimaryLocalExceptional
import Reservations.PrimaryLocalOneRecord
import Reservations.PrimaryLocalSingleHigh
import Reservations.TransferOnePaired
import Reservations.PaperZeroExceptional
import Reservations.PaperZeroFinish
import Reservations.PrimaryLocalOnce
import Reservations.PrimaryLocalIncidence
import Reservations.PrimaryLocalComplete
import Reservations.PrimaryLocalScalar
import Reservations.PrimaryLocalMateCount
import Reservations.TransferLongOff
import Reservations.PaperZeroFunded
/-!
# Remaining incidence tests after the automatic owner bounds

The scalar tests at n=0 and at low n=2 are discharged. The high
n=2 case only needs the two smaller live-mass estimates for isolated
owners. The single-representation case has one further isolated
discount. The path calculation itself uses incidence-specific bounds.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.TwoFlows
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {Z : D.Family} {q : D.SinglePair j}
    (reg : D.Regular) (hh : D.Distinct) {raw : J → ℕ}

structure OwnerCases (Z : D.Family) : Prop where
  once : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    D.Represented (row q) → ¬twice D (row q) → D.ht q.i < D.height (D.mark q.k) →
    ¬paired q → D.Represented (D.mark q.k) → (∃ y, D.mark y = row q) →
    (∃ B : RowPair D (row q), D.mark B.u = D.value q.i (!q.b) + D.mark B.t) →
    1712 < remainingCount Z q → ¬representedPath D j → ZeroData.Limit Z j 640
  isolated : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    twice D (row q) → D.height (D.mark q.k) = D.ht q.i → ¬representedPath D j →
    (¬D.Represented (D.mark q.k) → ¬D.Represented (D.mark q.i) → ZeroData.Limit Z j 640) ∧
    (D.Represented (D.mark q.k) → ZeroData.Limit Z j 720)

include reg hh
theorem paired_low_pass (hz : Z j = .single q) (tw : twice D (row q))
    (lo : D.ht q.i < D.height (D.mark q.k)) (a : paired q)
    (p : Pick Z q (raw j)) : singleOK Z q (raw j) := by
  have cost := LowerPanel.Mate.low_mate reg hh hz tw lo a
  have cap : raw j ≤ 1728 := by
    rw [p.tight (.inr ⟨a,lo⟩)]
    apply Nat.ceil_le.mpr
    norm_num
    exact cost
  have c : (raw j:ℝ) ≤ 1728 := by exact_mod_cast cap
  apply regular_pass q ((rho_double q tw lo.le).trans (by norm_num))
  simp only [allowance,firstCount,sourceTarget,debit,tw.repr,lo,lo.not_gt,a,not_true_eq_false,
    ↓reduceIte]
  split_ifs <;> norm_num [targets] <;> linarith only [c]

theorem eligible (pick : ∀ j (q : D.SinglePair j), Z j = .single q → Pick Z q (raw j))
    (h : OwnerCases Z) : Individual Z raw := by
  intro j q hz hp _
  change singleOK Z q (raw j)
  by_cases rep : D.Represented (row q)
  swap
  · exact no_row_pass q rep
  by_cases tw : twice D (row q)
  swap
  · apply one_pass q rep tw (pick j q hz)
    rcases lt_trichotomy (D.height (D.mark q.k)) (D.ht q.i) with lt|eq|lt
    · exact one_paired reg hh q hz rep tw lt
    · exact OneHigh.single_high reg hh tw hz rep eq
    exact OneLow.unique_discount reg hh tw hz rep lt (h.once j q hz hp rep tw lt)
  have sel := pick j q hz
  rcases lt_trichotomy (D.height (D.mark q.k)) (D.ht q.i) with lt|eq|lt
  · obtain ⟨M,b,e⟩ := high_paired q reg hh lt rep
    exact (Third.single_at reg hh q lt e tw).elim
  · have tall := sel.high tw eq
    have risk := rho_double q tw eq.ge
    have lim := h.isolated j q hz hp tw eq
    by_cases yes : D.Represented (D.mark q.k)
    · have grid : raw j ≤ 1984 ∨ raw j = 2016 := by
        have b := tall.grid
        omega
      have short : raw j = 2016 → shortUpper q := fun bad =>
        Classical.byContradiction fun long => long_off reg hh q tall.exceptional eq yes long bad
      exact smaller_pass q risk rep (high_720 q tw eq yes grid short) (by norm_num)
        (fun no => (lim no).2 yes)
    by_cases lower : D.Represented (D.mark q.i)
    · exact high_ordinary q tw eq yes lower tall.grid
    exact smaller_pass q risk rep (high_640 q tw eq yes lower tall.cap) (by norm_num)
      (fun no => (lim no).1 yes lower)
  by_cases pair : paired q
  · exact paired_low_pass reg hh hz tw lt pair sel
  exact low_unpaired q tw lt pair (sel.low tw lt pair).grid

structure LocalTests (Z : D.Family) (raw : J → ℕ) : Prop where
  zero : ZeroData.LocalTests Z
  owners : OwnerCases Z
  paths : FixedShares.Words Z (reserved Z raw)

theorem incidence [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ) (ex : TopExclusion D)
    (pick : ∀ j (q : D.SinglePair j), Z j = .single q → Pick Z q (raw j))
    (h : LocalTests Z raw) : Incidence Z raw := by
  obtain ⟨T,c,r,e,s⟩ := ZeroData.from_checks reg hh hg ex (h.zero.checks reg hh)
  exact ⟨⟨T,c,T.geometric reg hh hg ex r e s⟩,eligible reg hh pick h.owners,h.paths⟩

#print axioms incidence
end Reservations.Selection.System.Transfer.TwoFlows
