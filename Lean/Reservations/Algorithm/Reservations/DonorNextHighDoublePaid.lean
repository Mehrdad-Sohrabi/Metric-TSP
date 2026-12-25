import Reservations.DonorNextHighDoubleCap

/-! # §13. Prices in both directions for high double complete incidences -/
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


open SharedBits PartnerCharge HighExact
namespace HighDouble

def tariff (n : ℕ) : ℕ := if n = 2016 then 1064 else 1096

def needs (p : D.SinglePair j) (n : ℕ) : Prop :=
  n ≠ 2016 ∧ ((DoubleSheet.which p) = .highShort ∨ (DoubleSheet.which p) = .highFull)

theorem free_payment (f : DoubleSheet.Form) (a : f.info.cat = 5) {n : ℕ}
    (ok : ¬(n ≠ 2016 ∧ (f = .highShort ∨ f = .highFull))) :
    QSingle.Pays f.info.col f.table.full.side.port (tariff n) := by
  apply QSingle.pays
  by_cases eq : n = 2016
  · rw [tariff,ite_eq_left eq]
    cases f <;> first | contradiction | decide +kernel
  rw [tariff,ite_eq_right eq]
  cases f <;> first | contradiction | decide +kernel | exact (ok ⟨eq,.inl rfl⟩).elim |
    exact (ok ⟨eq,.inr rfl⟩).elim
end HighDouble

variable {M : J → Menu (A:=A)}
    (v : LocalMenus Z (changeAt Z raw) M)
    (adj : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
    (hp : Z j = .single p) (hq : Z k = .single q)
    (rep : D.Represented (row p)) (rq : D.Represented (row q))
    (eq : q.i = i) (hi : high p) (tw : twice D (row p))
    (pick : Pick Z p (raw j))

include reg hh hi tw
theorem FittedExact.high_rate {m : Menu (A:=A)} (h : FittedExact Z raw p m)
    (ok : ¬HighDouble.needs p (raw j)) :
    DoubleSheet.Rate p m (HighDouble.tariff (raw j)) := by
  obtain ⟨B,_,rfl⟩ := h.doubled tw
  apply DoubleSheet.rated reg hh tw B
  exact HighDouble.free_payment _ ((DoubleSheet.data reg hh tw).2.1.trans ((cat_five tw.repr).mpr hi)) ok

include adj e hp hq rq eq pick
include v in
theorem LocalMenus.upper_double (rate : DoubleSheet.Rate p (M j) (HighDouble.tariff (raw j))) :
    let t := 1024 + ticks D (fun x s => QSingle.excessEvent Z p k i b x s ∧ x (D.mark p.i) ≠ 0)
    t ≤ (quote M j k (D.value i b) : ℝ) ∧ t ≤ (quote M k j (D.value i b) : ℝ) := by
  have bound := HighDouble.price reg hh adj hp hq eq e hi tw pick
  obtain ⟨m,r,y⟩ := v.partner reg hh adj e hp hq tw.repr rq eq
  have mark := (edge reg hh adj p q e).flip.owner hh eq
  rw [eq] at mark
  obtain ⟨z,u⟩ := rate (b:=b) mark ⟨k,e⟩ _ m r y
  exact ⟨bound.trans (Nat.cast_le.mpr u),bound.trans (Nat.cast_le.mpr z)⟩

include v in
theorem LocalMenus.high_double (rate : DoubleSheet.Rate p (M j) (HighDouble.tariff (raw j)))
    (reduced : ticks D (QSingle.excessEvent Z p k i b) ≤
      ticks D (fun x s => QSingle.excessEvent Z p k i b x s ∧ x (D.mark p.i) ≠ 0)) :
    priced Z M j k i b ∧ priced Z M k j i b := by
  have y := v.upper_double reg hh adj e hp hq rq eq hi tw pick rate
  have t := (QSingle.charge_split reg hh adj e p).trans (add_le_add_right reduced 1024)
  exact ⟨t.trans y.1,flip_price.trans (t.trans y.2)⟩

theorem SheetsExact.double_price (h : SheetsExact Z raw M) (ok : ¬HighDouble.needs p (raw j))
    (reduced : ticks D (QSingle.excessEvent Z p k i b) ≤
      ticks D (fun x s => QSingle.excessEvent Z p k i b x s ∧ x (D.mark p.i) ≠ 0)) :
    priced Z M j k i b ∧ priced Z M k j i b :=
  LocalMenus.high_double reg hh h.localMenus adj e hp hq rq eq hi tw pick
    ((h p hp tw.repr).high_rate reg hh hi tw ok) reduced

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.LocalMenus.upper_double
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.SheetsExact.double_price
