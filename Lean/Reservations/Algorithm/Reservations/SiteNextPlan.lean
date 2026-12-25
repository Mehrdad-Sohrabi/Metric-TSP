import Reservations.SiteNextAnchors
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Indexing and building a physical connector family (§12.5)

Given a selected set of removals and a distinct original final edge
at each one, the labels, orientations and every deactivated allowance
are canonical. The remaining tests concern the current components.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 2400
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}
structure Selection (W : Realized L T) where
  sites : Finset (Fin L.m)
  edge : Fin L.m → Label (n+1)
  inc : ∀ i ∈ sites, farClass L i
  present : ∀ i ∈ sites, edge i ∈ W.plan.G
  final : ∀ i ∈ sites, Realized.FinalLabel i (edge i)
  distinct : Set.InjOn edge sites

namespace Selection
variable (B : Selection W)

def pick (j : Fin B.sites.card) := B.sites.orderEmbOfFin rfl j.rev
def keep : Fin B.sitesᶜ.card → Fin L.m := B.sitesᶜ.orderEmbOfFin rfl

theorem reverse : StrictAnti B.pick :=
  fun _ _ h => (B.sites.orderEmbOfFin rfl).strictMono (Fin.rev_lt_rev.mpr h)

theorem forward : StrictMono B.keep := (B.sitesᶜ.orderEmbOfFin rfl).strictMono

theorem mem (j) : B.pick j ∈ B.sites := B.sites.orderEmbOfFin_mem rfl _

theorem apart (j l) : B.keep j ≠ B.pick l := by
  have p : B.keep j ∉ B.sites := mem_compl.mp (B.sitesᶜ.orderEmbOfFin_mem rfl _)
  exact fun e => p (e.symm ▸ B.mem l)

theorem image : univ.image B.pick = B.sites := by
  ext i
  rw [mem_image]
  constructor
  · rintro ⟨j,_,rfl⟩; exact B.mem j
  intro h
  obtain ⟨j,hj⟩ : ∃ j, B.sites.orderEmbOfFin rfl j = i :=
    (B.sites.range_orderEmbOfFin rfl).ge h
  exact ⟨j.rev,mem_univ _,by rw [pick,Fin.rev_rev,hj]⟩

theorem card : B.sitesᶜ.card + B.sites.card = L.m :=
  B.sites.card_compl_add_card.trans (Fintype.card_fin _)

def displaced (l) := B.edge (B.pick l)

theorem shifted : copies univ B.displaced ≤ W.plan.G := by
  have inj : Function.Injective B.displaced := fun _ _ e =>
    B.reverse.injective (B.distinct (B.mem _) (B.mem _) e)
  exact (Multiset.le_iff_subset (Multiset.Nodup.map inj univ.nodup)).mpr fun e he => by
    obtain ⟨j,_,rfl⟩ := mem_copies.mp he
    exact B.present _ (B.mem j)

def primary := W.plan.G - copies univ B.displaced

theorem split : W.plan.G = B.primary + copies univ B.displaced :=
  (tsub_add_cancel_of_le B.shifted).symm

variable (full : ∀ R, (L.localPlan R).Full)

def first (l : Fin B.sites.card) :=
  chooseAnchor (B.inc _ (B.mem l)) (full _)
    (show (L.step (B.pick l)).U ∈ (L.step (B.pick l)).ends from mem_insert_self ..)

def second (l : Fin B.sites.card) :=
  chooseAnchor (B.inc _ (B.mem l)) (full _)
    (show (L.step (B.pick l)).V ∈ (L.step (B.pick l)).ends from
      mem_insert_of_mem (mem_singleton_self _))

def leftLink (l) := L.anchorLink (L.final_sub _ _ (B.first full l).final)
def rightLink (l) := L.anchorLink (L.final_sub _ _ (B.second full l).final)

def sideA (l : Fin B.sites.card) : Action → Piece (n+1)
  | .on => L.U (B.pick l)
  | .offLeft => L.U (B.pick l)
  | .offRight => L.V (B.pick l)

def sideB (l : Fin B.sites.card) : Action → Piece (n+1)
  | .on => L.C (B.pick l)
  | .offLeft => L.V (B.pick l) ∪ L.C (B.pick l)
  | .offRight => L.U (B.pick l) ∪ L.C (B.pick l)

def allow (l : Fin B.sites.card) : Action → Labels (n+1)
  | .on => L.finalLabels (B.pick l) (L.U (B.pick l))
  | .offLeft => L.offLabels (B.pick l)
  | .offRight => L.offLabelsW (B.pick l)

theorem labels (l s) (f) (h : f ∈ B.allow l s) : Links (B.sideA l s) (B.sideB l s) f := by
  cases s with
  | on => exact (mem_filter.mp (L.finalLabels_sub _ h)).2
  | offLeft => exact (mem_filter.mp h).2
  | offRight => exact (mem_filter.mp h).2

def family : SiteData W.plan B.sitesᶜ.card B.sites.card where
  site := B.pick
  anti := B.reverse
  ord := B.keep
  mono := B.forward
  apart := B.apart
  e := B.displaced
  keepOn := B.rightLink full
  reserveOn := B.leftLink full
  A := B.sideA
  B := B.sideB
  S := B.allow
  base := B.primary
  split := B.split
  keepOn_link := by
    intro l
    rw [W.right,W.principal]
    exact L.anchorLink_links (L.final_sub _ _ (B.second full l).final)
  linkOn := fun l => L.anchorLink_links (L.final_sub _ _ (B.first full l).final)
  linkLeft := by
    intro l
    have h := W.plan.pair (B.pick l)
    rw [W.left,W.right] at h
    obtain ⟨u,hu,v,hv,eq⟩ := h
    exact ⟨u,hu,v,mem_union_left _ hv,eq⟩
  linkRight := by
    intro l
    have h := W.plan.pair (B.pick l)
    rw [W.left,W.right] at h
    obtain ⟨u,hu,v,hv,eq⟩ := h
    exact ⟨v,hv,u,mem_union_left _ hu,eq.trans Sym2.eq_swap⟩
  allow := B.labels

end Selection
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Selection.family
