import Reservations.WallTransit
import Reservations.RegionalCreditBalance
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §8, rule (ii). The split may depend on the inner set. The two tested
directions start at the original parent, so each costs exactly the
arrival price. No information from higher rows is needed here. -/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadPole Column
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 8500
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {T K₀ : Finset (Label (n+1))}
    (hn : 0 < n+1) (C : ChildTrees d) (L : d.Schedules hx)
    (hc : IsMetric c) (ht : IsKruskal (-c) K₀) (P : d.Region)
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge d hx
local notation "𝕗" => portionAt (T:=T) C 𝔼 hc ht
local notation "𝕄" => site_lossCell hn C L hc ht (T:=T) 𝕣 P
local notation "G" => edgeGraph (C.tree P)
local notation "E" => Grid.excess x P.P
variable {R : d.Region} {p q : Fin P.children.card} {r : HeadTripod.Rows C}

variable (K : Piece (n+1) → Prop)
/-- Each admissible cut gets one common split and only two original
parent prices. In particular the quantifier on the split is inside
the quantifier on the cut. -/
def commonAt : Prop :=
  ∀ A, HeadTripod.Witness.admissible (d:=d) hn 𝕣 K P.P A →
    ∃ p q, (G).Adj p q ∧
      ∃ i ∈ flexDirs hn C 𝕗 𝕣 K P.P P p q, ∃ j ∈ flexDirs hn C 𝕗 𝕣 K P.P P p q,
      i ≠ j ∧ source C i ⊆ A ∧ source C j ⊆ (P.P ∪ A)ᶜ ∧
      destination C i = P.P ∧ destination C j = P.P ∧
      ((C.fullPrescription T).links 𝔼 hc ht).s (Fin.castAdd _ i.1) = arrival hc d.u P.P ∧
      ((C.fullPrescription T).links 𝔼 hc ht).s (Fin.castAdd _ j.1) = arrival hc d.u P.P

def ruleTwoRange (P : d.Region) : Prop :=
  𝕣 ∉ P.P ∧ P.P ∉ L.removals ∧ (y:ℝ) < Grid.excess x P.P ∧ Grid.excess x P.P < 2 ∧
    (0.4 ≤ Grid.excess x P.P ∨ (site_lossCell hn C L hc ht (T:=T) 𝕣 P).large.card = 3)

end Reservations.Laminar.HeadSite.Access
