import Reservations.DonorNextDoubleLow

/-! # §13. Verifying high double prices, including the three extreme tallies -/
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
open PartnerCharge UpperPanel

variable {n : ℕ} (tw : twice D (row p)) (hi : high p)
include tw hi

theorem high_free (un : ¬D.Represented (D.mark p.k))
    (grid : n ≤ 1920 ∨ n = 1952 ∨ n = 1984 ∨ n = 2016) :
    Affordable p n (which p).table.record := by
  have eq : D.height (D.mark p.k) = D.ht p.i := hi
  have off : ¬low p := eq.not_gt
  have z := (cat_five tw.repr).mpr hi
  unfold Affordable
  rw [Form.price_eq]
  rcases grid with cap|rfl|rfl|rfl
  · have bound : (n:ℝ) ≤ 1920 := by exact_mod_cast cap
    have n₁ : n ≠ 2016 := by omega
    have n₂ : n ≠ 1984 := by omega
    have n₃ : n ≠ 1952 := by omega
    by_cases yes : D.Represented (D.mark p.i) <;>
      norm_num [base,z,TwoFlows.rho,designation,debit,eq,yes,un,tw.repr,sourceTarget,
        tw,targets,which,off,Form.prices,n₁,n₂,n₃] <;>
      constructor <;> linarith only [bound]
  all_goals by_cases yes : D.Represented (D.mark p.i) <;>
    norm_num [base,z,TwoFlows.rho,designation,debit,eq,yes,un,tw.repr,sourceTarget,
      tw,targets,which,off,Form.prices]

theorem high_limit (up : D.Represented (D.mark p.k)) (cap : n ≤ 1984) :
    Affordable p n (which p).table.record := by
  have eq : D.height (D.mark p.k) = D.ht p.i := hi
  have off : ¬low p := eq.not_gt
  have z := (cat_five tw.repr).mpr hi
  have bound : (n:ℝ) ≤ 1984 := by exact_mod_cast cap
  have n₁ : n ≠ 2016 := by omega
  unfold Affordable
  rw [Form.price_eq]
  by_cases yes : D.Represented (D.mark p.i) <;>
    by_cases sh : shortUpper p <;>
      by_cases opp : oppositeLow p <;>
        norm_num [base,z,TwoFlows.rho,designation,debit,eq,yes,up,tw.repr,sourceTarget,
          tw,targets,which,off,Form.prices,n₁,sh,opp] <;>
        constructor <;> linarith only [bound]

theorem high_max (up : D.Represented (D.mark p.k))
    (sh : shortUpper p) (no : ¬D.Represented (D.mark p.i)) :
    Affordable p 2016 (which p).table.record := by
  have eq : D.height (D.mark p.k) = D.ht p.i := hi
  have off : ¬low p := eq.not_gt
  have z := (cat_five tw.repr).mpr hi
  unfold Affordable
  rw [Form.price_eq]
  norm_num [base,z,TwoFlows.rho,designation,debit,eq,up,no,tw.repr,sourceTarget,
    tw,targets,which,off,Form.prices,sh]

include reg hh in
theorem high_charge (hp : Z j = .single p) (pay : Pick Z p (raw j)) :
    Affordable p (Paired.current Z raw p) (which p).table.record := by
  have eq : D.height (D.mark p.k) = D.ht p.i := hi
  rw [changed_count hp tw eq.ge (fun t => eq.not_gt t.1)]
  have t := pay.high tw hi
  have grid := t.grid
  by_cases up : D.Represented (D.mark p.k)
  · by_cases top : raw j = 2016
    · rw [top]
      obtain ⟨sh,no⟩ := extreme_short reg hh tw hi up t top
      exact high_max tw hi up sh no
    exact high_limit tw hi up (by omega)
  exact high_free tw hi up grid

omit hi in
include reg hh in
theorem charged (hp : Z j = .single p) (pay : Pick Z p (raw j)) :
    Affordable p (Paired.current Z raw p) (which p).table.record := by
  rcases all_cases reg hh tw with lo|hi
  · exact low_charge reg hh tw lo hp pay
  exact high_charge reg hh tw hi hp pay

omit hi in
include reg hh in
theorem physical {B : ResidualPair D (row p)} (o : Oriented p B)
    (hp : Z j = .single p) (pay : Pick Z p (raw j)) :
    Realizes p (Paired.current Z raw p) (((which p).table.plan B).menu) :=
  realizes reg hh tw o (charged reg hh tw hp pay)

end DoubleSheet

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.DoubleSheet.physical
