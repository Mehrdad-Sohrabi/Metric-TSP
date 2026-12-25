import Reservations.DonorNextDoubleRated
import Reservations.TransferLongOff

/-! # §13. The 2016 exclusion when both donor marks have representations -/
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
open UpperPanel PartnerCharge

include reg hh

theorem short_excludes (tw : twice D (row p)) (sh : shortUpper p) :
    ¬D.Represented (D.mark p.i) := by
  obtain ⟨B⟩ := tw.pair
  have top := lower_on_short B reg hh sh
  obtain ⟨u,h,_⟩ := sh
  have e := (cancel_right (mark_row p h)).symm
  rintro ⟨v,t,c,d,lt,rep⟩
  have same := D.inj (D.unique_top (D.repr_top _ _ lt rep) top)
  rw [same] at rep
  have eq := rep.symm.trans e
  by_cases a : c = B.d
  · have r := B.left
    rw [a] at eq
    conv at eq => rhs; lhs; rw [r]
    rw [add_assoc] at eq
    exact slot_add_slot_ne hh _ _ _ _ _ _ (add_left_cancel eq).symm
  rw [bool_neP a] at eq
  have r := B.right
  conv at eq => rhs; lhs; rw [r]
  rw [add_assoc] at eq
  exact slot_add_slot_ne hh _ _ _ _ _ _ (add_left_cancel eq).symm

theorem extreme_short {n : ℕ} (tw : twice D (row p)) (hi : high p)
    (upper : D.Represented (D.mark p.k))
    (t : HighTally Z p n) (large : n = 2016) :
    shortUpper p ∧ ¬D.Represented (D.mark p.i) := by
  have sh : shortUpper p := by
    by_contra no
    exact long_off reg hh p t.exceptional hi upper no large
  exact ⟨sh,short_excludes reg hh tw sh⟩

omit hh reg in
theorem changed_count (hp : Z j = .single p) (tw : twice D (row p))
    (le : D.ht p.i ≤ D.height (D.mark p.k)) (free : ¬lowPair p) (raw : J → ℕ) :
    Paired.current Z raw p = raw j := by
  rw [Paired.current,firstCount,ite_eq_left tw.repr,Isolated.revise_off _ hp (fun x => le.not_gt x.1)]
  simp [changeAt,hp,free]

theorem paired_count (hp : Z j = .single p) (tw : twice D (row p))
    (pr : paired p) (raw : J → ℕ) : Paired.current Z raw p = 1728 := by
  have lo := low_pair reg hh pr tw
  rw [Paired.current,firstCount,ite_eq_left tw.repr,change_eq reg hh hp ⟨lo,pr⟩ raw,
    boundAt,ite_eq_left tw]

end DoubleSheet

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.DoubleSheet.short_excludes
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.DoubleSheet.extreme_short
