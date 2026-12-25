import Reservations.QDoubleJoint
import Reservations.DonorNextSelection
/-! # §13. Reallocate the lower double allowance to its sole Q incidence
A count of 1760 retains the special transfer. Every other count leaves
room to raise the reservation to 1744 within the existing table entry. -/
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


def Boost (p : D.SinglePair j) : Prop := low p ∧ twice D (row p) ∧ ¬paired p
def liftCount (n : ℕ) : ℕ := if n = 1760 then 1760 else 1744
def booked (Z : D.Family) (raw : J → ℕ) (j : J) : ℕ :=
  match Z j with
  | .single p => if Boost p then liftCount (raw j) else changeAt Z raw j
  | _ => changeAt Z raw j

theorem unchanged (hp : Z j = .single p) (off : ¬ Boost p) :
    Isolated.revise Z (booked Z raw) j = Isolated.revise Z (changeAt Z raw) j := by
  simp only [Isolated.revise,booked,hp,ite_eq_right off]

theorem lift_eq (hp : Z j = .single p) (good : Boost p) :
    Isolated.revise Z (booked Z raw) j = liftCount (raw j) := by
  rw [Isolated.revise_off _ hp (fun h => good.1.asymm h.1)]
  simp only [booked,hp,ite_eq_left good]

namespace DoubleSheet
variable {n : ℕ} (tw : twice D (row p)) (lo : low p)
include reg hh tw lo
theorem low_range (no : ¬paired p) (grid : n ≤ 1744 ∨ n = 1760) :
    Affordable p n (which p).table.record := by
  have un := upper_absent reg hh lo tw
  have lt : D.ht p.i < D.height (D.mark p.k) := lo
  have z := (cat_zero tw.repr).mpr lo
  unfold Affordable
  rw [Form.price_eq]
  rcases grid with cap|rfl
  · have bound : (n:ℝ) ≤ 1744 := by exact_mod_cast cap
    have ne : n ≠ 1760 := by omega
    by_cases yes : D.Represented (D.mark p.i) <;>
      norm_num [base,z,TwoFlows.rho,designation,debit,lt,lt.not_gt,yes,un,tw.repr,sourceTarget,
        tw,targets,which,lo,no,Form.prices,ne] <;>
      constructor <;> linarith only [bound]
  by_cases yes : D.Represented (D.mark p.i) <;>
    norm_num [base,z,TwoFlows.rho,designation,debit,lt,lt.not_gt,yes,un,tw.repr,sourceTarget,
      tw,targets,which,lo,no,Form.prices]


end DoubleSheet

theorem lift_source (good : Boost p) (n : ℕ) : sourceTarget p (liftCount n) = sourceTarget p n := by
  have h : D.ht p.i < D.height (D.mark p.k) := good.1
  by_cases eq : n = 1760 <;> simp [sourceTarget,h,good.2.1.repr,good.2.2,good.2.1,liftCount,eq]

theorem lift_floor (good : Boost p) (n : ℕ) (C : Bool) : (liftCount n:ℝ) ≤ price p n C := by
  have h : D.ht p.i < D.height (D.mark p.k) := good.1
  have u := designation_range p
  have v := debit_range p
  unfold price
  simp only [sourceTarget,h,good.2.1.repr,good.2.2,good.2.1,not_true_eq_false,↓reduceIte,liftCount]
  split_ifs <;> norm_num [targets] <;> linarith only [u.1,u.2,v.1]

include reg hh
theorem booked_room (hp : Z j = .single p) (off : ¬ D.pairedChild j) (sel : Pick Z p (raw j))
    (path : representedPath D j) (C : Bool) :
    enlarged Z (Isolated.revise Z (booked Z raw)) j C = enlarged Z (Isolated.revise Z raw) j C := by
  by_cases h : Boost p
  swap
  · refine Eq.trans ?_ (room_eq reg hh hp off sel path C)
    simp only [enlarged,surplus,TwoFlows.reserved,local_single _ p hp,hp,unchanged hp h]
  have r := h.2.1.repr
  have act := (remaining_upper reg hh p hp off r).trans sel.count
  have l : raw j ≤ liftCount (raw j) := by
    have grid := (sel.low h.2.1 h.1 h.2.2).grid
    unfold liftCount
    split <;> omega
  have a : (raw j:ℝ) ≤ liftCount (raw j) := by exact_mod_cast l
  have ub := lift_floor h (raw j) C
  have eq : price p (liftCount (raw j)) C = price p (raw j) C := by
    unfold price
    rw [lift_source h]
  simp only [enlarged,TwoFlows.reserved,surplus,hp,path,↓reduceIte,
    local_single _ p hp,lift_eq hp h,Isolated.revise_off raw hp (fun w => h.1.asymm w.1),
    firstCount,r,eq,max_eq_right (sub_nonneg.mpr ub),max_eq_right (sub_nonneg.mpr act),
    max_eq_right (sub_nonneg.mpr (act.trans a)),max_eq_right (sub_nonneg.mpr (a.trans ub))]
  ring

def BoostMenu (p : D.SinglePair j) (m : Menu (A:=A)) : Prop :=
  Boost p → m.record = (DoubleSheet.which p).table.record

theorem book_menus (v : LocalMenus Z (changeAt Z raw) M)
    (cov : ∀ {j : J} (p : D.SinglePair j), Z j = .single p → BoostMenu p (M j)) :
    LocalMenus Z (booked Z raw) M := by
  intro j k adj p hp r
  have u := v adj p hp r
  by_cases h : Boost p
  swap
  · rwa [unchanged hp h]
  refine ⟨u.listed,?_,u.port,u.group⟩
  rw [cov p hp h,lift_eq hp h,firstCount,ite_eq_left r]
  apply DoubleSheet.low_range reg hh h.2.1 h.1 h.2.2
  unfold liftCount
  split <;> decide

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.booked_room
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.book_menus
