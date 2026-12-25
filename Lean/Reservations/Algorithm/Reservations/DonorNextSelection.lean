import Reservations.DonorNextHighMenu
import Reservations.ZeroNextMenuComplete
import Reservations.QSingleUse

/-! # §13. A certified choice of one actual table row per owner -/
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


open PartnerCharge

namespace DoubleSheet

set_option maxHeartbeats 6000000 in
theorem low_payment (f : Form) (a : f.info.mate = false) (c : f.info.cat = 0) :
    QSingle.Pays f.info.col f.table.full.side.port 1072 := by
  apply QSingle.pays
  cases f <;> first | contradiction | decide +kernel

theorem low_rate (reg : D.Regular) (hh : D.Distinct) (tw : twice D (row p))
    (lo : low p) (no : ¬paired p) (B : ResidualPair D (row p)) :
    Rate p (((which p).table.plan B).menu) 1072 := by
  apply rated reg hh tw B
  apply low_payment
  · rw [which,ite_eq_left lo,ite_eq_right no]
    split <;> rfl
  exact (data reg hh tw).2.1.trans ((cat_zero tw.repr).mpr lo)

end DoubleSheet

/-- This records how a chosen row can be used by the edge estimates. The
table is chosen once per owner, even if both its incidences are used. -/
structure Fitted (Z : D.Family) (raw : J → ℕ) (p : D.SinglePair j) (m : Menu (A:=A)) : Prop where
  localRow : Realizes p (Paired.current Z raw p) m
  tied : ¬twice D (row p) → paired p → m = ((Paired.sheet p).plan p).menu
  lowerOne : low p → ¬twice D (row p) → ¬paired p → QSingle.Rated p m
  higherOne : high p → ¬twice D (row p) →
    m = HigherOne.menu p (raw j) ∧ DoubleSheet.Rate p m (HigherOne.tariff (raw j))
  doubled : twice D (row p) → ∃ B : ResidualPair D (row p),
    DoubleSheet.Oriented p B ∧ m = ((DoubleSheet.which p).table.plan B).menu

def Sheets (Z : D.Family) (raw : J → ℕ) (M : J → Menu (A:=A)) : Prop :=
  ∀ {j : J}, ∀ p : D.SinglePair j, Z j = .single p → D.Represented (row p) →
    Fitted Z raw p (M j)

variable {M : J → Menu (A:=A)}

theorem Sheets.localMenus (s : Sheets Z raw M) : LocalMenus Z (changeAt Z raw) M :=
  fun _ p hp rep => (s p hp rep).localRow

theorem Sheets.rateSingles (s : Sheets Z raw M) : RateSingles Z M :=
  fun _ _ p _ hp _ rep _ _ lo one un => (s p hp rep).lowerOne lo one un

include reg hh

theorem Fitted.doubleQ {m : Menu (A:=A)} (h : Fitted Z raw p m)
    (lo : low p) (tw : twice D (row p)) :
    DoubleSheet.Rate p m (if paired p then 1056 else 1072) := by
  obtain ⟨B,_,rfl⟩ := h.doubled tw
  split
  next yes => exact DoubleSheet.paired_rate reg hh tw yes B
  next no => exact DoubleSheet.low_rate reg hh tw lo no B

theorem fit_exists (hp : Z j = .single p) (rep : D.Represented (row p))
    (pick : Pick Z p (raw j)) : ∃ m, Fitted Z raw p m := by
  by_cases tw : twice D (row p)
  · obtain ⟨B,o⟩ := DoubleSheet.orientation reg hh tw
    exact ⟨_,DoubleSheet.physical reg hh tw o hp pick,fun no => (no tw).elim,
      fun _ no => (no tw).elim,fun _ no => (no tw).elim,fun _ => ⟨B,o,rfl⟩⟩
  by_cases pair : paired p
  · exact ⟨_,Paired.physical reg hh hp rep tw pair raw,fun _ _ => rfl,
      fun _ _ no => (no pair).elim,fun hi => (HigherOne.regular hi reg hh pair).elim,
      fun t => (tw t).elim⟩
  by_cases lo : low p
  · obtain ⟨m,r,u⟩ := LowerOne.realize reg hh hp rep lo pair tw pick
    exact ⟨m,r,fun _ q => (pair q).elim,fun _ _ _ => u,
      fun hi => (lo.ne' hi).elim,fun t => (tw t).elim⟩
  have hi : high p := by
    rcases lt_trichotomy (D.ht p.i) (D.height (D.mark p.k)) with h|h|h
    · exact (lo h).elim
    · exact h.symm
    exact (pair (high_paired p reg hh h rep)).elim
  obtain ⟨r,u⟩ := HigherOne.physical reg hh hp rep hi tw pick
  exact ⟨_,r,fun _ q => (pair q).elim,fun h => (lo h).elim,
    fun _ _ => ⟨rfl,u⟩,fun t => (tw t).elim⟩

theorem sheets_exist (sel : ∀ j (p : D.SinglePair j), Z j = .single p → Pick Z p (raw j)) :
    ∃ M, Sheets Z raw M := by
  have one (j : J) : ∃ m, ∀ (p : D.SinglePair j), Z j = .single p →
      D.Represented (row p) → Fitted Z raw p m := by
    by_cases active : marked Z j
    · obtain ⟨p,hp,rep⟩ := active
      obtain ⟨m,h⟩ := fit_exists reg hh hp rep (sel j p hp)
      refine ⟨m,fun q hq _ => ?_⟩
      obtain rfl := Profile.single.inj (hp.symm.trans hq)
      exact h
    exact ⟨⟨EmptyRow.sheet false false, fun _ => ⟨0,Absent.g0⟩⟩,
      fun p hp rep => (active ⟨p,hp,rep⟩).elim⟩
  choose M h using one
  exact ⟨M,fun {_} p hp rep => h _ p hp rep⟩

theorem actual_menus (sel : ∀ j (p : D.SinglePair j), Z j = .single p → Pick Z p (raw j)) :
    ∃ M, LocalMenus Z (changeAt Z raw) M ∧ RateSingles Z M ∧ Sheets Z raw M := by
  obtain ⟨M,h⟩ := sheets_exist reg hh sel
  exact ⟨M,h.localMenus,h.rateSingles,h⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.actual_menus
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Fitted.doubleQ
