import CloudCoverPrinted
import CloudCoverRepairs
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Keep the link between opposite copies and the charged minimum
through the final signed-system certificate. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Cover Laminar Multi Wall Purchase Purchase.Offer Purchase.Offer.Diagram
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 9800

abbrev LinkedDisplay := Display × List Repair

inductive LinkedCover {n m : ℕ} (c : Edge n → ℝ) (least : Fin m → Edge n)
    (budget : ℝ) (out : LinkedDisplay) : Prop where
  | printed {L : Family n} {C : Type} [Fintype C] {F : Offer n (Fin m) L.Node C}
    (D : Diagram F L.cells)
    {S : ∀ p, Finset (Test (L.Child p))} {d : Dir (Fin m) → ℕ}
    (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (ok : D.Admissible) (lam : D.Nested) (est : D.ProjAt c)
    (size : m + 1 = n) (inj : Function.Injective d)
    (matching : Lists out.2 (mateRow d least))
    (delivery : Delivery F S c d least budget out.1)

variable {n m : ℕ} {L : Family n}
    {heads : Fin m → Heads L} {labels : Fin m → Finset (Label n)}
    {r : Fin n} {c : Edge n → ℝ} {least : Fin m → Edge n}
    {A : Type} [Fintype A] {D : Diagram (offer r heads labels) L.cells}
    {S : ∀ p, Finset (Test (L.Child p))} {d : Dir (Fin m) → ℕ}
    {budget : ℝ} {out : LinkedDisplay}

theorem link_aux (lam : D.Nested)
    (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (size : m + 1 = n) (inj : Function.Injective d)
    (Y : A → Placed D)
    (matching : Lists out.2 (mateRow d least))
    (delivery : Delivery ((offer r heads labels).withAux (fun a => (Y a).col c))
      S c d least budget out.1) : LinkedCover c least budget out := by
  let aux := fun a => (Y a).col c
  let P := D.withAux (offer r heads labels) aux
  have ok : P.Admissible := withAux_admissible D (offer_no_aux _ _ _)
    (fun a => ⟨Placed.splitData Y c a⟩)
  have nest : P.Nested := withAux_nested D lam
  exact .printed P all ok nest (Diagram.projAt_of_transfers _ nest
    (Diagram.verified_transfers _)) size inj matching delivery


theorem LinkedCover.forget (h : LinkedCover c least budget out) :
    PrintedCover c least budget out.1 := by
  obtain ⟨D,all,ok,lam,est,size,inj,_,delivery⟩ := h
  exact .printed D all ok lam est size inj delivery

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.link_aux
#print axioms Reservations.Paper.DirectedLP.LinkedCover.forget
