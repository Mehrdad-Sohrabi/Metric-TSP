import Reservations.ZeroNextRPaid
/-! # §13. Preserve the two physical owner budgets while reserving for ordinary triples -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry PartnerCharge SharedBits
open Isolated (revise)
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

namespace RSingle

theorem fixed_source (h : Eligible p) (m n : ℕ) :
    sourceTarget p m = sourceTarget p n := by
  rw [sourceTarget,sourceTarget]
  simp only [h.1,h.2.1,not_true_eq_false,↓reduceIte]

theorem ordinary_floor (h : Eligible p) (n : ℕ) (C : Bool) :
    (1856:ℝ) ≤ price p n C := by
  have lim := designation_range p
  have low := (debit_range p).1
  have u : 192 ≤ (sourceTarget p n).α + 2*(sourceTarget p n).β := by
    simp only [sourceTarget,h.1,h.2.1,h.2.2.1,h.level.not_gt,not_true_eq_false,↓reduceIte]
    split_ifs <;> norm_num [targets]
  cases C <;> simp only [price,Bool.false_eq_true,↓reduceIte] <;>
    linarith only [lim.1,lim.2,low,u]

include reg hh
theorem ordinary_room (hp : Z j = .single p) (un : ¬ D.pairedChild j)
    (sel : Pick Z p (raw j)) (path : representedPath D j)
    (cap : Eligible p → ⌈bill Z p⌉₊ ≤ 1856) (C : Bool) :
    enlarged Z (Isolated.revise Z (raised Z raw)) j C =
      enlarged Z (Isolated.revise Z raw) j C := by
  by_cases h : Eligible p
  swap
  · refine Eq.trans ?_ (booked_room reg hh hp un sel path C)
    simp only [enlarged,surplus,TwoFlows.reserved,local_single _ p hp,hp,off hp h]
  have sub : preCount Z p ≤ bill Z p := by
    apply EmptyRow.counted_mono
    exact fun _ _ v => .inl v
  have l : raw j ≤ ⌈bill Z p⌉₊ := by
    rw [sel.tight (.inl h.2.1)]
    exact Nat.ceil_mono (UpperPanel.remaining_pre.trans sub)
  have a : (raw j:ℝ) ≤ (⌈bill Z p⌉₊:ℝ) := by exact_mod_cast l
  have act := (remaining_upper reg hh p hp un h.1).trans sel.count
  have ub : (⌈bill Z p⌉₊:ℝ) ≤ price p (raw j) C :=
    le_trans (by exact_mod_cast cap h) (ordinary_floor h (raw j) C)
  have eq : price p ⌈bill Z p⌉₊ C = price p (raw j) C := by
    unfold price
    rw [fixed_source h _ (raw j)]
  simp only [enlarged,TwoFlows.reserved,surplus,hp,path,↓reduceIte,
    local_single _ p hp,on hp h,Isolated.revise_off raw hp (fun w => h.level.not_gt w.1),
    firstCount,h.1,eq,max_eq_right (sub_nonneg.mpr ub),max_eq_right (sub_nonneg.mpr act),
    max_eq_right (sub_nonneg.mpr (act.trans a)),max_eq_right (sub_nonneg.mpr (a.trans ub))]
  ring

end RSingle
end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.ordinary_room
