import Reservations.StopRows
import Reservations.SiteAccessMute
import Reservations.SiteStopRefund
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The head payment after a geometric stop
The loss still uses the same erased primary flow. The restoration
part now uses a larger zero-price set, certified by the strict
stopping lemma.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1 HeadPole Column
set_option maxHeartbeats 4600000
set_option maxRecDepth 5800
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "𝕀" => Fin (Fintype.card C.Edge)
local notation "W" => siteWeights C L hc hK (T := T) root
local notation "D" => cellOf hn C W
local notation "ℓ" => lost hn C 𝔼 hc hK (T := T) W root
local notation "𝔸" => adjOf C
variable (en stop : Piece n → Prop)

open Assembly

def stoppedLifts (U : Finset (Cities n)) : Prop :=
  ∃ V, Family.lift V = U ∧ V ∈ L.removals ∧ root ∉ V ∧ geometricStop L V

def activeAfter (U : Piece n) := en U ∧ ¬geometricStop L U
def stopAfter (U : Piece n) := stop U ∨ geometricStop L U

local notation "𝔞" => activeAfter L en
local notation "𝔰" => stopAfter L stop
local notation "𝚇" => eraseAt (T:=T) C L root en stop
local notation "𝚂" => muteUnit C L hc hK (T:=T) root 𝔞 𝔰
local notation "𝔪" => stoppedLifts L root

theorem extra_stops (U : Finset (Cities n)) :
    muteLift L root 𝔞 𝔰 U ↔ 𝔪 U ∨ muteLift L root en stop U := by
  constructor
  · rintro ⟨V,hv,hm,hr,hst,ha⟩
    by_cases hg : geometricStop L V
    · exact .inl ⟨V,hv,hm,hr,hg⟩
    exact .inr ⟨V,hv,hm,hr,hst.resolve_right hg, fun he => ha ⟨he,hg⟩⟩
  rintro (⟨V,hv,hm,hr,hg⟩|⟨V,hv,hm,hr,hst,ha⟩)
  · exact ⟨V,hv,hm,hr,.inr hg,fun he => he.2 hg⟩
  exact ⟨V,hv,hm,hr,.inl hst,fun he => ha he.1⟩

theorem stopped_unit {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
    (U : Finset (Cities n)) :
    stoppedUnit 𝔪 (diagramWith hn root (fullLabels d C (T := T))
      (paperHeadsWith_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) C
        (sitePortion (T := T) C) hT root) hn2 hT hc)
      ((sitePool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root).erase 𝚇) U ≤
      (Column.J:ℝ) * 𝚂 U := by

  by_cases h : 𝔪 U
  · unfold stoppedUnit
    rw [ite_eq_left h]
    exact mul_nonneg J_nonneg (mute_nn C L hc hK root 𝔞 𝔰 U)
  unfold stoppedUnit
  rw [ite_eq_right h, muteUnit, extra_stops, or_iff_right h]
  exact muted_unit hn C L hc hK root en stop hn2 hT U

theorem stopped_need (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
    (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}) (z : ℝ) :
    stoppedNeedOf hn C L hc hK 𝔪 hn2 hT root K htop hsingle z 𝚇 ≤
      ((sitePool hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hT root).erase 𝚇).loss
        ((C.fullPrescription T).links L hc hK).ledger.m +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        𝚂 U *
          max 0 (PrimaryFlow.Program.volumeCap x root z U) := by
  unfold stoppedNeedOf
  rw [withTails_eq hn C hc (sitePortion (T := T) C) hn2 hT root]
  exact need_le_of_unit root z
    (fun U => stoppedUnit_nonneg 𝔪 _ _ U)
    (fun U => stopped_unit hn C L hc hK root en stop (keep := K) (htop := htop) (hsingle := hsingle)
      hn2 hT U)


def restorationSaving (U : Piece n) :=
  afterField C L root en stop U - afterField C L root 𝔞 𝔰 U

def restorationTotal :=
  ∑ U ∈ members c ∩ L.removals, arrival hc d.u U * restorationSaving C L root en stop U

theorem saving_eq (U : Piece n) (hm : U ∈ L.removals) :
    restorationSaving C L root en stop U =
      if root ∉ U ∧ geometricStop L U ∧ (en U ∨ ¬stop U)
      then HeadT1.restore (Grid.excess x U) else 0 := by
  by_cases hr : root ∈ U <;> by_cases hg : geometricStop L U <;>
    by_cases he : en U <;> by_cases hs : stop U <;>
    simp [restorationSaving,afterField,uncharged,activeAfter,stopAfter,muted,hr,hg,he,hs,hm]

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.stopped_need
#print axioms Reservations.Laminar.HeadSite.Access.saving_eq
