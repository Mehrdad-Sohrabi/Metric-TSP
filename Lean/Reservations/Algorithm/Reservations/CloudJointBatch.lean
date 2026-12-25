import Reservations.SiteNextPlan
import Reservations.CloudJointSlots
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A selected set of connectors without a fixed assignment of
displaced edges. The static slot data are used only for labels and
test sets. The entire physical base comes from a variation. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 2400
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}

structure Batch (W : Realized L T) where
  sites : Finset (Fin L.m)
  inc : ∀ i ∈ sites, farClass L i

namespace Batch
variable (B : Batch W)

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


def active (a : Fin B.sites.card → Action) := (activeOf a).image B.pick

theorem active_sub (a : Fin B.sites.card → Action) : B.active a ⊆ B.sites := by
  rintro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact B.mem _

theorem active_stable (a b : Fin B.sites.card → Action) (i : Fin B.sites.card)
    (hab : ∀ j, j < i → a j = b j) {j : Fin L.m} (lt : B.pick i < j) :
    (j ∈ B.active a ↔ j ∈ B.active b) := by
  unfold active
  simp only [mem_image,activeOf,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨l,h,rfl⟩
    exact ⟨l,(hab l (B.reverse.lt_iff_gt.mp lt)) ▸ h,rfl⟩
  rintro ⟨l,h,rfl⟩
  exact ⟨l,(hab l (B.reverse.lt_iff_gt.mp lt)).symm ▸ h,rfl⟩

end Batch
end Reservations.Assembly.Discount.Cutoff
