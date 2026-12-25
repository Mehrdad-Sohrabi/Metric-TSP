import Reservations.DonorNextHighDoubleRepair
import Reservations.QSingleChoose

/-! # §13. Simultaneous selection preserving all high tariffs
The two alternative records are used only at high doubles when the
exceptional 2016 count is absent. Every single and every low double
keeps the same selection tests, including the ordinary credit range. -/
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

/-- This records how a chosen row can be used by the edge estimates. The
table is chosen once per owner, even if both its incidences are used. -/
structure FittedRich (Z : D.Family) (raw : J → ℕ) (p : D.SinglePair j) (m : Menu (A:=A)) : Prop where
  localRow : Realizes p (Paired.current Z raw p) m
  tied : ¬twice D (row p) → paired p → m = ((Paired.sheet p).plan p).menu
  lowerOne : low p → ¬twice D (row p) → ¬paired p → QSingle.Rated p m ∧ LowerOne.Exact p m
  higherOne : high p → ¬twice D (row p) →
    HighExact.Exact p m ∧ HighExact.Priced p m
  high_rate : high p → twice D (row p) → DoubleSheet.Rate p m (HighDouble.tariff (raw j))
  doubled : low p → twice D (row p) → ∃ B : ResidualPair D (row p),
    DoubleSheet.Oriented p B ∧ m = ((DoubleSheet.which p).table.plan B).menu

def SheetsRich (Z : D.Family) (raw : J → ℕ) (M : J → Menu (A:=A)) : Prop :=
  ∀ {j : J}, ∀ p : D.SinglePair j, Z j = .single p → D.Represented (row p) →
    FittedRich Z raw p (M j)

variable {M : J → Menu (A:=A)}

theorem SheetsRich.localMenus (s : SheetsRich Z raw M) : LocalMenus Z (changeAt Z raw) M :=
  fun _ p hp rep => (s p hp rep).localRow

theorem SheetsRich.rateSingles (s : SheetsRich Z raw M) : RateSingles Z M :=
  fun _ _ p _ hp _ rep _ _ lo one un => ((s p hp rep).lowerOne lo one un).1

include reg hh

theorem FittedRich.doubleQ {m : Menu (A:=A)} (h : FittedRich Z raw p m)
    (lo : low p) (tw : twice D (row p)) :
    DoubleSheet.Rate p m (if paired p then 1056 else 1072) := by
  obtain ⟨B,_,rfl⟩ := h.doubled lo tw
  split
  next yes => exact DoubleSheet.paired_rate reg hh tw yes B
  next no => exact DoubleSheet.low_rate reg hh tw lo no B


theorem rich_fit (hp : Z j = .single p) (rep : D.Represented (row p))
    (pick : Pick Z p (raw j)) : ∃ m, FittedRich Z raw p m ∧ Flexible p m := by
  by_cases change : high p ∧ twice D (row p)
  · obtain ⟨hi,tw⟩ := change
    obtain ⟨m,localRow,fee⟩ := HighDouble.exists_charged reg hh tw hi hp pick
    exact ⟨m,⟨localRow,fun one => (one tw).elim,fun _ one => (one tw).elim,
      fun _ one => (one tw).elim,fun _ _ => fee,fun lo => (lo.ne' hi).elim⟩,
      fun _ one => (one tw).elim⟩
  obtain ⟨m,f,x⟩ := flex_fit reg hh hp rep pick
  exact ⟨m,⟨f.localRow,f.tied,f.lowerOne,f.higherOne,fun h t => (change ⟨h,t⟩).elim,
    fun _ => f.doubled⟩,x⟩

theorem rich_exists (sel : ∀ j (p : D.SinglePair j), Z j = .single p → Pick Z p (raw j)) :
    ∃ M, SheetsRich Z raw M ∧ FlexibleRows Z M := by
  have one (j : J) : ∃ m, ∀ (p : D.SinglePair j), Z j = .single p →
      D.Represented (row p) → FittedRich Z raw p m ∧ Flexible p m := by
    by_cases active : marked Z j
    · obtain ⟨p,hp,rep⟩ := active
      obtain ⟨m,h⟩ := rich_fit reg hh hp rep (sel j p hp)
      refine ⟨m,fun q hq _ => ?_⟩
      obtain rfl := Profile.single.inj (hp.symm.trans hq)
      exact h
    exact ⟨⟨EmptyRow.sheet false false, fun _ => ⟨0,Absent.g0⟩⟩,
      fun p hp rep => (active ⟨p,hp,rep⟩).elim⟩
  choose M h using one
  exact ⟨M,fun {_} p hp rep => (h _ p hp rep).1,fun {_} p hp rep => (h _ p hp rep).2⟩

open SharedBits PartnerCharge
variable
    (h : SheetsRich Z raw M)
    (adj : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
    (hp : Z j = .single p) (hq : Z k = .single q)
    (rep : D.Represented (row p)) (rq : D.Represented (row q))
    (eq : q.i = i) (hi : high p) (once : ¬twice D (row p))
include reg hh h adj e hp hq rep rq eq hi once

theorem SheetsRich.upper :
    let t := 1024 + ticks D (fun x s => QSingle.excessEvent Z p k i b x s ∧ x (D.mark p.i) ≠ 0)
    t ≤ (quote M j k (D.value i b) : ℝ) ∧ t ≤ (quote M k j (D.value i b) : ℝ) := by
  obtain ⟨B,f,fit,fee,_⟩ := ((h p hp rep).higherOne hi once).2
  have bound := HighExact.segment_price reg hh B adj hp hq eq e hi once f fit
  obtain ⟨m,r,y⟩ := LocalMenus.partner reg hh h.localMenus adj e hp hq rep rq eq
  have mark := (edge reg hh adj p q e).flip.owner hh eq
  rw [eq] at mark
  obtain ⟨v,u⟩ := fee (b:=b) mark ⟨k,e⟩ _ m r y
  exact ⟨bound.trans (Nat.cast_le.mpr u),bound.trans (Nat.cast_le.mpr v)⟩

theorem SheetsRich.high_price (reduced : ticks D (QSingle.excessEvent Z p k i b) ≤
    ticks D (fun x s => QSingle.excessEvent Z p k i b x s ∧ x (D.mark p.i) ≠ 0)) :
    priced Z M j k i b ∧ priced Z M k j i b := by
  have y := h.upper reg hh adj e hp hq rep rq eq hi once
  have t := (QSingle.charge_split reg hh adj e p).trans (add_le_add_right reduced 1024)
  exact ⟨t.trans y.1,flip_price.trans (t.trans y.2)⟩


omit rep once in
theorem SheetsRich.double_price (tw : twice D (row p)) (pick : Pick Z p (raw j))
    (reduced : ticks D (QSingle.excessEvent Z p k i b) ≤
      ticks D (fun x s => QSingle.excessEvent Z p k i b x s ∧ x (D.mark p.i) ≠ 0)) :
    priced Z M j k i b ∧ priced Z M k j i b :=
  LocalMenus.high_double reg hh h.localMenus adj e hp hq rq eq hi tw pick
    ((h p hp tw.repr).high_rate hi tw) reduced

omit once in
theorem SheetsRich.price (pick : Pick Z p (raw j))
    (reduced : ticks D (QSingle.excessEvent Z p k i b) ≤
      ticks D (fun x s => QSingle.excessEvent Z p k i b x s ∧ x (D.mark p.i) ≠ 0)) :
    priced Z M j k i b ∧ priced Z M k j i b := by
  by_cases tw : twice D (row p)
  · exact h.double_price reg hh adj e hp hq rq eq hi tw pick reduced
  exact h.high_price reg hh adj e hp hq rep rq eq hi tw reduced
end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.rich_exists
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.SheetsRich.price
