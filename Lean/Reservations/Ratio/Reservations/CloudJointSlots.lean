import Reservations.CloudJointScenario
import Reservations.CloudKruskalPurchase

/-! Keep principal slots unchanged, and choose a purchase in the quotient
only for ordinary secondary rows. -/
noncomputable section
namespace Reservations
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly.Discount.Cutoff Incidence Incidence.Plan
variable {n m k : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {P : Plan n L.m}

namespace Bands.Schedules.Realized
variable (W : Realized L T)
    (A : Finset (Fin L.m)) (ext : Fin L.m → Label n)

def row (i : Fin L.m) : Slot L i :=
  if L.Principal i then Slot.original W i else W.order A ext i

def baseTree : Labels n := W.plan.G.toFinset.filter fun e => L.stage e = 0

def leftover (i : Fin L.m) : Labels n :=
  if L.Principal i then ∅ else W.more A ext i

def starting (Q : Labels n) : Edges n :=
  (W.baseTree \ Q).val + ∑ i, (W.leftover A ext i).val

end Bands.Schedules.Realized

def Incidence.Plan.SiteData.rebuild (D : SiteData P m k)
    (W : Realized L T) (A : Finset (Fin L.m)) (ext : Fin L.m → Label n)
    (Q : Labels n) : D.Variation where
  start := W.starting A ext Q
  first := fun j => (W.row A ext (D.ord j)).mate
  second := fun j => (W.row A ext (D.ord j)).link
  alt := fun j => (W.row A ext (D.ord j)).swap
  left := fun j => (W.row A ext (D.ord j)).U
  right := fun j => (W.row A ext (D.ord j)).V
  principal := fun j => (W.row A ext (D.ord j)).C

end Reservations
