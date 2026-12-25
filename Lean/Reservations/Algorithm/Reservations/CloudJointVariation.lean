import Reservations.CloudJointClock

/-! Ordinary attachments can be chosen in the quotient formed by the
active connectors, while connector positions and actions stay fixed. -/
noncomputable section
namespace Reservations.Incidence.Plan.SiteData
open Finset TSPGap RecursiveTSP.Pricing Attachments Attachments.Connectors Ranked
variable {n M m k : ℕ} {P : Plan n M} (D : SiteData P m k)

structure Variation (D : SiteData P m k) where
  start : Edges n
  first : Fin m → Label n
  second : Fin m → Label n
  alt : Fin m → Label n
  left : Fin m → Finset (Fin n)
  right : Fin m → Finset (Fin n)
  principal : Fin m → Finset (Fin n)

namespace Variation
variable {D} (S : D.Variation) (lev : Fin M → ℕ) (a : Fin k → Action)
def core : Edges n :=
  S.start + copies univ (fun l => D.fixedOf l (a l)) + copies (activeOf a) D.pair

def graph : Edges n := S.core a + copies univ (fun l => D.reserved l (a l))

def product : Edges n := S.graph a + copies univ S.first + copies univ S.second

def atRow (j : Fin m) : Edges n :=
  S.core a + copies (univ.filter fun l : Fin k => D.place lev a l ≤ j.val)
    (fun l => D.reserved l (a l)) +
    copies (Iio j) S.first + copies (Iio j) S.second

def atSite (l : Fin k) : Edges n :=
  S.core a + copies (rankedBefore (D.place lev a) (D.ticket lev a) l)
    (fun l => D.reserved l (a l)) +
    copies (univ.filter fun j : Fin m => j.val < D.place lev a l) S.first +
    copies (univ.filter fun j : Fin m => j.val < D.place lev a l) S.second

structure Replayed : Prop where
  ordinary : ∀ j, Joined (S.atRow lev a j) (S.left j) ∧
    Joined (S.atRow lev a j) (S.right j) ∧ Joined (S.atRow lev a j) (S.principal j)
  connected : (support (S.product a)).Connected
  allowed : ∀ l, ∃ X Y, Joined (S.atSite lev a l) X ∧ Joined (S.atSite lev a l) Y ∧
    Links X Y (D.reserved l (a l)) ∧ ∀ f ∈ D.S l (a l), Links X Y f

end Variation
end Reservations.Incidence.Plan.SiteData
