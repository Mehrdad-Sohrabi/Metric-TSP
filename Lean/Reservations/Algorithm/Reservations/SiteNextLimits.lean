import Reservations.SiteNextPrice
import Reservations.SiteConnectorInputs
import Reservations.SiteLimits
import Reservations.SiteTodaySettled
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Verifying the active and inactive connector prices (§12.5)

At a chosen site, use every final contact on the active test and
every admissible partner and principal label on the two inactive tests.
Only the active allowance requires a new connectivity argument.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 4500000
set_option maxRecDepth 11000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}

def anchorFee (L : d.Schedules hx) (i : Fin L.m) (e : Label (n+1)) :=
  Bands.surcharge (L.price i) (c e)

def lossAt (D : SiteData W.plan m k) (l : Fin k) :=
  L.memberDeficit (D.site l) + anchorFee L (D.site l) (D.keepOn l) +
    anchorFee L (D.site l) (D.reserveOn l)

def tariff (D : SiteData W.plan m k) (b : Fin k → ℝ) : Terms k :=
  ⟨fun l => L.adjustedUnit (D.site l), fun l => (L.step (D.site l)).rate x,b,lossAt D⟩

/-- Physical labels and order required by the connector procedure. -/
structure Routed (D : SiteData W.plan m k) : Prop where
  good : ∀ l, connectorClass L (D.site l)
  on : ∀ a l, a l = .on → D.mixAllowed a l = L.finalLabels (D.site l) (L.step (D.site l)).U
  left : ∀ l, D.S l .offLeft = L.offLabels (D.site l)
  right : ∀ l, D.S l .offRight = L.offLabelsW (D.site l)
  mate : ∀ l, ∃ A, ∃ h : A ∈ L.contactsAt (D.site l) (L.step (D.site l)).V,
    D.keepOn l = L.anchorLink h
  test : ∀ l, ∃ A, ∃ h : A ∈ L.contactsAt (D.site l) (L.step (D.site l)).U,
    D.reserveOn l = L.anchorLink h

namespace Routed
variable (R : Routed D) (V : SiteValidMix D) (b : Fin k → ℝ) (band : ∀ l, b l ≤ Bands.ratio)
local notation "κ" => Windows.clipped d

theorem clip_contact {i : Fin L.m} {p A : Piece (n+1)}
    (hp : p ∈ (L.step i).ends) (h : A ∈ L.contactsAt i p) :
    (κ) (L.anchorLink h) = L.adjustedUnit i * (1 + anchorFee L i (L.anchorLink h)) :=
  (L.anchor_adjusted hp h).1

include R in
theorem priced (l : Fin k) :
    (κ) (D.keepOn l) = L.adjustedUnit (D.site l) * (1 + anchorFee L (D.site l) (D.keepOn l)) ∧
    (κ) (D.reserveOn l) = L.adjustedUnit (D.site l) * (1 + anchorFee L (D.site l) (D.reserveOn l)) := by
  obtain ⟨Y,hy,eqY⟩ := R.mate l
  obtain ⟨X,hx,eqX⟩ := R.test l
  rw [eqY,eqX]
  exact ⟨clip_contact (mem_insert_of_mem (mem_singleton_self _)) hy,
    clip_contact (mem_insert_self ..) hx⟩

include R in
theorem on_eq (a : Fin k → Action) (l : Fin k) (hon : a l = .on) :
    (V.tests a).S l ⊆ cutEdges ((V.tests a).U l) ∧
    (V.tests a).deficit x l ((L.step (D.site l)).rate x) = L.memberDeficit (D.site l) := by
  have hU : (V.tests a).U l = (L.step (D.site l)).U := by
    change D.tested l (a l) = _
    rw [hon]
    change W.plan.U (D.site l) = _
    rw [W.left]; rfl
  have hS : (V.tests a).S l = L.finalLabels (D.site l) (L.step (D.site l)).U := R.on a l hon
  rw [Ranked.deficit,hU,hS,L.deficit_eq]
  exact ⟨(L.finalLabels_sub _).trans (between_sub_cut (L.principal_disjoint_U _)),rfl⟩

include R band in
theorem limits (a : Fin k → Action) (l : Fin k) :
    (V.orders a).Limits x (κ) (tariff D b) l := by
  obtain ⟨hu,hv,_⟩ := connector_inputs L _ (R.good l)
  obtain ⟨lo,hi,hb,hr⟩ := W.limits_prices (D.site l)
  refine ⟨hu.rate_low,hu.rate_high,(L.adjustedUnit_pos _).le,lo,band l,?_,?_,?_⟩
  · exact add_nonneg (add_nonneg (L.memberDeficit_nonneg hx _) (surcharge_nn ..)) (surcharge_nn ..)
  · intro h
    have he : a l = .on := (mem_filter.mp h).2
    obtain ⟨sub,defeq⟩ := R.on_eq V a l he
    refine ⟨sub,defeq.trans_le hu.deficit_small,anchorFee L (D.site l) (D.keepOn l),
      anchorFee L (D.site l) (D.reserveOn l),surcharge_nn ..,?_,?_,?_⟩
    · change (κ) (D.fixedOf l (a l)) ≤ _
      rw [he]
      exact (R.priced l).1.le
    · change (κ) (D.reserved l (a l)) ≤ _
      rw [he]
      exact (R.priced l).2.le
    change (V.tests a).deficit x l ((L.step (D.site l)).rate x) + _ + _ ≤ _
    rw [defeq]
    exact le_rfl
  intro h
  cases he : a l with
  | on => exact (h (mem_filter.mpr ⟨mem_univ _,he⟩)).elim
  | offLeft =>
    refine ⟨?_,hi,W.forbidden_offLeft_mix V a he (R.left l) hu⟩
    change (κ) (D.fixedOf l (a l)) ≤ _
    rw [he]; exact hb
  | offRight =>
    refine ⟨?_,hi,W.forbidden_offRight_mix V a he (R.right l) hv⟩
    change (κ) (D.fixedOf l (a l)) ≤ _
    rw [he]; exact hr
end Routed
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Routed.limits
