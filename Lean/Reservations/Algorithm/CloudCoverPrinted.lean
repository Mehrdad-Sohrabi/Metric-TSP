import CloudCoverDelivery
import Reservations.DonorAdvanceSkyResult
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The optimizer's output names all the occurrences in a concrete
admissible diagram. Geometry and the price guarantee refer to the
same issued packets. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Cover Laminar Multi Wall Purchase Purchase.Offer Purchase.Offer.Diagram
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 9800

inductive PrintedCover {n m : ℕ} (c : Edge n → ℝ) (least : Fin m → Edge n)
    (budget : ℝ) (out : Display) : Prop where
  | printed {L : Family n} {C : Type} [Fintype C] {F : Offer n (Fin m) L.Node C}
    (D : Diagram F L.cells)
    {S : ∀ p, Finset (Test (L.Child p))} {d : Dir (Fin m) → ℕ}
    (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (ok : D.Admissible) (lam : D.Nested) (est : D.ProjAt c)
    (size : m + 1 = n) (inj : Function.Injective d)
    (delivery : Delivery F S c d least budget out)

variable {n m : ℕ} {L : Family n}
    {heads : Fin m → Heads L} {labels : Fin m → Finset (Label n)}
    {r : Fin n} {c : Edge n → ℝ} {least : Fin m → Edge n}
    {A : Type} [Fintype A] {D : Diagram (offer r heads labels) L.cells}
    {S : ∀ p, Finset (Test (L.Child p))} {d : Dir (Fin m) → ℕ}
    {budget : ℝ} {out : Display}

theorem print_aux (lam : D.Nested)
    (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (size : m + 1 = n) (inj : Function.Injective d)
    (Y : A → Placed D)
    (delivery : Delivery ((offer r heads labels).withAux (fun a => (Y a).col c))
      S c d least budget out) : PrintedCover c least budget out := by
  let aux := fun a => (Y a).col c
  let P := D.withAux (offer r heads labels) aux
  have ok : P.Admissible := withAux_admissible D (offer_no_aux _ _ _)
    (fun a => ⟨Placed.splitData Y c a⟩)
  have nest : P.Nested := withAux_nested D lam
  exact .printed P all ok nest (Diagram.projAt_of_transfers _ nest
    (Diagram.verified_transfers _)) size inj delivery

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.print_aux
