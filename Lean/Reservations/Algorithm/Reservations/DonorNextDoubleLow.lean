import Reservations.DonorNextPriceLimits

/-! # §13. Verifying both state prices for the low double records -/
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


namespace DoubleSheet
open PartnerCharge

def Form.prices : Form → Pair
  | .pairedBare => ⟨1354,2560⟩
  | .pairedFull => ⟨1354,2336⟩
  | .lowBare => ⟨1418,2688⟩
  | .lowFull => ⟨1514,2656⟩
  | .highBare => ⟨1498,2848⟩
  | .highFull => ⟨1530,2688⟩
  | .highLong => ⟨1741,2780⟩
  | .highShort => ⟨1741,2780⟩
  | .highBoth => ⟨1773,2712⟩

theorem Form.price_eq (s : Form) : s.table.record.cost = s.prices := by cases s <;> rfl

variable {n : ℕ} (tw : twice D (row p)) (lo : low p)
include reg hh tw lo

theorem low_paired (pr : paired p) : Affordable p 1728 (which p).table.record := by
  have un := upper_absent reg hh lo tw
  have lt : D.ht p.i < D.height (D.mark p.k) := lo
  have z := (cat_zero tw.repr).mpr lo
  have pay := price_fixed (q:=p) ⟨lo,pr⟩ tw.repr 1728
  unfold Affordable
  rw [Form.price_eq]
  by_cases yes : D.Represented (D.mark p.i) <;>
    norm_num [base,z,TwoFlows.rho,designation,debit,lt,lt.not_gt,yes,un,tw.repr,pay,targets,
      which,lo,pr,Form.prices]

theorem low_free (no : ¬paired p) (grid : n ≤ 1728 ∨ n = 1760) :
    Affordable p n (which p).table.record := by
  have un := upper_absent reg hh lo tw
  have lt : D.ht p.i < D.height (D.mark p.k) := lo
  have z := (cat_zero tw.repr).mpr lo
  unfold Affordable
  rw [Form.price_eq]
  rcases grid with cap|rfl
  · have bound : (n:ℝ) ≤ 1728 := by exact_mod_cast cap
    have ne : n ≠ 1760 := by omega
    by_cases yes : D.Represented (D.mark p.i) <;>
      norm_num [base,z,TwoFlows.rho,designation,debit,lt,lt.not_gt,yes,un,tw.repr,sourceTarget,
        tw,targets,which,lo,no,Form.prices,ne] <;>
      constructor <;> linarith only [bound]
  by_cases yes : D.Represented (D.mark p.i) <;>
    norm_num [base,z,TwoFlows.rho,designation,debit,lt,lt.not_gt,yes,un,tw.repr,sourceTarget,
      tw,targets,which,lo,no,Form.prices]

theorem low_charge (hp : Z j = .single p) (pay : Pick Z p (raw j)) :
    Affordable p (Paired.current Z raw p) (which p).table.record := by
  by_cases mate : paired p
  · rw [paired_count reg hh hp tw mate]
    exact low_paired reg hh tw lo mate
  have le : D.ht p.i ≤ D.height (D.mark p.k) := (show D.ht p.i < _ from lo).le
  rw [changed_count hp tw le (fun t => mate t.2)]
  exact low_free reg hh tw lo mate (pay.low tw lo mate).grid

end DoubleSheet

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.DoubleSheet.low_charge
