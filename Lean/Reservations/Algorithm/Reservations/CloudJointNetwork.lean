import Reservations.CloudJointExchange
import Reservations.CloudJointCausal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The same interface covers bridges and the plan of split trees.
The side and prerequisites for a row are functions of the active
indices in that row's band alone. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Bands.Schedules.Realized
set_option maxHeartbeats 2400000
set_option maxRecDepth 9100
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full} {h : ℝ}

structure Network (B : Batch W) (full : ∀ R, (L.localPlan R).Full) (h : ℝ) where
  hh : h ∈ Set.Ioc 0 0.07204
  apart : ∀ l, (B.first full l).A ≠ (B.second full l).A
  side : Finset (Fin L.m) → Finset (Fin L.m)
  prior : Finset (Fin L.m) → ℤ → Fin L.m → Labels (n+1)
  side_stable : ∀ A C j, (∀ i, (L.site i).level = j → (i ∈ A ↔ i ∈ C)) →
    ∀ i, (L.site i).level = j → (i ∈ side A ↔ i ∈ side C)
  prior_stable : ∀ A C j, (∀ i, (L.site i).level = j → (i ∈ A ↔ i ∈ C)) →
    prior A j = prior C j
  order : ∀ A ⊆ B.sites, CableOrder L T A (B.ext full) h (prior A)
  accessible : ∀ A ⊆ B.sites, ∀ i ∈ A, ∃ Z : Piece (n+1),
    (∀ x ∈ Z, ∀ y ∈ Z, (edgeGraph (prior A (L.site i).level i ∪
      L.cables (A.filter fun k => k < i) (B.ext full) (L.site i).level)).Reachable x y) ∧
    ∀ X ∈ L.finalContactsAt i (if i ∈ side A then L.V i else L.U i), X ⊆ Z

namespace Network
variable (N : B.Network full h) (hT : Bands.Greedy L.priorityKey T)

def age (L : d.Schedules hx) (i : Fin L.m) :=
  (univ.filter fun j : Fin L.m => (L.site j).level < (L.site i).level).card

theorem age_le {i j : Fin L.m} (le : (L.site i).level ≤ (L.site j).level) :
    age L i ≤ age L j :=
  card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp h).2).trans_le le⟩

theorem age_lt {i j : Fin L.m} (lt : (L.site i).level < (L.site j).level) :
    age L i < age L j := by
  apply card_lt_card
  refine ⟨fun _ h => mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp h).2).trans lt⟩, ?_⟩
  intro bad
  exact (lt_irrefl _) (mem_filter.mp (bad (mem_filter.mpr ⟨mem_univ i,lt⟩))).2

theorem above {j : ℤ} (a b : Fin B.sites.card → Action) (l : Fin B.sites.card)
    (hab : ∀ k, k < l → a k = b k) (hi : (L.site (B.pick l)).level < j) :
    ∀ i, (L.site i).level = j → (i ∈ B.active a ↔ i ∈ B.active b) := by
  intro i h
  apply B.active_stable a b l hab
  exact lt_of_not_ge fun bad => hi.not_ge (h ▸ level_mono bad)

def exchange (a : Fin B.sites.card → Action) :=
  W.omit (B.active a) (B.ext full) h (N.prior (B.active a))

def faces (a : Fin B.sites.card → Action) := B.active a ∩ N.side (B.active a)

theorem agree (a : Fin B.sites.card → Action) :
    ∀ i ∈ B.active a, i ∈ N.side (B.active a) ↔ i ∈ N.faces a :=
  fun _ hi => ⟨fun h => mem_inter.mpr ⟨hi,h⟩,fun h => (mem_inter.mp h).2⟩

include hT in
theorem accessible_frame (a : Fin B.sites.card → Action) :
    ∀ l, a l = .on →
      ∃ Z, Joined (L.priorFrame T (N.exchange a) (B.active a) (B.ext full) (B.pick l)).val Z ∧
        ∀ X ∈ L.finalContactsAt (B.pick l) ((Rotation.plan W (N.faces a)).U (B.pick l)), X ⊆ Z := by
  intro l on
  have act : B.pick l ∈ B.active a :=
    mem_image_of_mem B.pick (mem_filter.mpr ⟨mem_univ _,on⟩)
  obtain ⟨Z,inside,all⟩ := N.accessible _ (B.active_sub a) _ act
  refine ⟨Z,fun x hx y hy => W.omit_reach hT N.hh (B.valid full N.apart a)
    (N.order _ (B.active_sub a)) act (inside x hx y hy),?_⟩
  by_cases p : B.pick l ∈ N.faces a
  · rw [(Rotation.rotated W p).1]
    rw [ite_eq_left ((N.agree a _ act).mpr p)] at all
    exact all
  rw [(Orient.unchanged W p).1]
  rw [ite_eq_right (mt (N.agree a _ act).mp p)] at all
  exact all

def play (hT : Bands.Greedy L.priorityKey T) : B.Flexible full (age L) (B.ext full) where
  flip := N.faces
  omitted := N.exchange
  on := fun _ => inter_subset_left
  previous := by
    intro a b l hab i gt
    have same := above a b l hab gt
    rw [faces,faces,mem_inter,mem_inter]
    exact and_congr (same i rfl) (N.side_stable _ _ _ same _ rfl)
  stable := by
    intro a b l hab e gt
    exact W.omit_congr _ _ gt (fun i hi => B.active_stable a b l hab hi)
      (fun j h => N.prior_stable _ _ j (above a b l hab h))
  replay := by
    intro a
    exact (B.progressive full (N.faces a) hT
      (fun i hi => (direct_off L (B.inc i hi).1.2.1).1) a (N.exchange a)
      (W.omit_frame hT N.hh (B.valid full N.apart a) (N.order _ (B.active_sub a)))
      (N.accessible_frame hT a) (age L) (fun p => age_le p) (fun p => age_lt p)).replayed

end Network
end Reservations.Assembly.Discount.Cutoff.Batch
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.Network.play
