import Reservations.EqualSlots
import Reservations.HistoryQuote

/-!
# Base-table theorem for the purchased cographic system

This is the comparison before the exceptional rebates, transfers and
additional payments. The pointwise cut claims use the undiscounted
entries. The comparison of means uses the type-one discount.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 950000

variable {I J A : Type} [AddCommGroup A] [Module F A] [Fintype J] (D : System I J A)

structure BaseTables : Prop where
  profiles : ∀ j, Nonempty (D.Profile j)
  prices : ∀ {j} (p : D.Profile j), Matches (averages p.code) p.conditional ∧
    PriceBounds (combined (number p.code) (averages p.code))
  mean : ∀ {j} (p : D.Profile j),
    BaseComparison p.code (fun g => D.mean (fun x s => quote p.code g (p.read x s)))
  oneSymbol : ∀ {j} (p : D.Doubled j) (q : D.Doubled p.i),
    let c := Profile.double p
    BaseComparison c.code (fun g => D.mean (fun x s =>
      padding (historyQuote c.code g (c.read x s) (p.symbol q x s))/4))
  twoSymbols : ∀ {j} (p : D.Doubled j) (q : D.Doubled p.i) (a : D.Doubled q.i),
    let c := Profile.double p
    BaseComparison c.code (fun g => D.mean (fun x s =>
      historyQuote c.code g (c.read x s) (p.symbol q x s) (q.symbol a x s)))
  single : ∀ {j} (h : D.SinglePair j) (x : Mask A) (s : J → Bool),
    x (D.mark j) = 0 →
    D.preferred x s (D.value h.i h.b) = D.preferred x s (D.value h.k h.c) →
    ∀ a b : Fin 3,
    let p := Profile.single h
    let n := rightBit (p.addr x s)
    let c := p.item x s
    unit ≤ Selection.debit c n false a b + Selection.debit c n true a b +
      fundedFloor (D.symbol x s h.i h.b) + fundedFloor (D.symbol x s h.k h.c)
  double : ∀ {j} (p : D.Doubled j) (q : D.Profile p.i) (x : Mask A) (s : J → Bool),
    x (D.mark j) = 0 → ∀ pad a b : Fin 3,
    let u := Doubled.initialSymbol p q x s pad
    ∃ f, (q.zero ^^ f) = p.d ∧ Doubled.Paid p q x s u a b f p.k p.b ∧
      Doubled.Paid p q x s u a b (!f) p.l p.c

theorem baseTables (reg : D.Regular) (hh : D.Distinct) (rest : D.ChildRestriction) :
    D.BaseTables := by
  refine ⟨D.has_profile hh,?_,fun p => p.base reg hh,
    fun p q => p.base_one q reg hh, fun p q a => p.base_two q a reg hh,?_,?_⟩
  · intro j p
    have he : p.conditional = scaledTotal p.code :=
      funext fun u => funext fun r => p.conditional_price reg hh r u
    rw [he]
    exact ⟨match_averages _,price_certificate _⟩
  · intro j h
    exact h.payment hh
  · intro j p q
    exact p.pay_both q hh rest

end Reservations.Selection.System

namespace Reservations.Cover.CycleTree.Physical
open TSPGap
open scoped Classical

variable {I : Type} [Fintype I] {n : ℕ} {K E : Type} {G : Groups n I K}
    (A : Physical G E) [Fintype E] {f : Sides (I := I) (n := n)}
    {idx : A.Chord → ℕ} (o : CycleTree.Order A.basis f idx)

theorem purchased_tables (span : Spans G Set.univ) (cut : A.Elementary f)
    (del : A.basis.Deletable) : o.system.BaseTables :=
  o.system.baseTables (A.regular o span cut) (A.system_distinct o del cut)
    (o.child_restriction (A.childLaw o span cut del))

end Reservations.Cover.CycleTree.Physical
#print axioms Reservations.Cover.CycleTree.Physical.purchased_tables
