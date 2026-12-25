import CloudFlexWiringDormant
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Simultaneous assignment of all four types of requests

A single pass through demand records chooses the directed attachments.
All child graphs use the same output of that pass. The membership test
inside a region determines the local contacts, including repeated
occurrences in the input.
-/
namespace Reservations.Paper.Attach
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule Discount
open Assembly.Cheap SmallCut Flex
set_option maxHeartbeats 2900000
set_option maxRecDepth 9400

abbrev Backbone := (Cells × Sides) × Sides × List Delete
abbrev Orders := List Demand × List Backbone
def insertContacts (S : Sides) (R : Backbone) : RegionData :=
  (R.1,(R.2.1,S),R.2.2)

def attach (n : ℕ) (O : Orders) := linksFrom n (O.2.map (insertContacts (assignAll O.1)))

noncomputable section
open scoped Classical
section Logs
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
  {L : D.Schedules hx} {I : Type} {P : ContactPlan L I}
  {B : ∀ R, (L.localPlan R).BlockTrees} {R : D.Region} {D₀ : Backbone}

structure Layout (B : ∀ R, (L.localPlan R).BlockTrees)
    (R : D.Region) (D₀ : Backbone) : Prop where
  labels : (D₀.1.1.map (members n)).toFinset = R.children
  full : ListsEdges R R.fullEdges D₀.1.2
  base : ListsEdges R ((L.localPlan R).liftEdges (B R).all) D₀.2.1
  listed : ∀ a ∈ D₀.2.2, ∃ s ∈ (L.localPlan R).steps, DeleteFor s a
  complete : ∀ s ∈ (L.localPlan R).steps, ∃ a ∈ D₀.2.2, DeleteFor s a

def Realizes (P : ContactPlan L I) (V : I → Demand) : Prop :=
  ∀ i, members n (assign (V i)).1 = P.source i ∧ members n (assign (V i)).2 = P.target i

theorem Layout.install [Fintype I] {V : I → Demand} {J : List I}
    (h : Layout B R D₀) (hr : Realizes P V) (hj : ∀ j, j ∈ J) :
    RegionLog P B R (insertContacts (assignAll (J.map V)) D₀) := by
  refine ⟨h.labels,h.full,h.base,?_,h.listed,h.complete⟩
  intro u v
  constructor
  · rintro ⟨e,hm,hs,ht⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    have h₁ := (hr j).1.symm.trans hs
    have h₂ := (hr j).2.symm.trans ht
    have hR := Grid.child_unique (L.removal_parent _ (P.removed j))
      (show P.source j ∈ R.children by rw [h₁]; exact R.kid_mem _)
    exact ⟨⟨j,hR⟩,h₁,h₂⟩
  · rintro ⟨j,hs,ht⟩
    exact ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨j.val,hj _,rfl⟩,rfl⟩,
      (hr j.val).1.trans hs,(hr j.val).2.trans ht⟩

end Logs
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {Z : SiteRequests L} {A : ExtraAttachments L}

abbrev Request (Z : SiteRequests L) (a : Fin L.m → ℝ) (A : ExtraAttachments L) :=
  AllId Z a A ⊕ Dormant L

structure Catalog (Z : SiteRequests L) (a : Fin L.m → ℝ) (A : ExtraAttachments L)
    (V : Request Z a A → Demand) : Prop where
  primary : ∀ j, Offered (Z.correctFor j) (Z.mass j) (V (.inl (.inl (.inl j))))
  far : ∀ j, Offered (farEligible j) (a j.val) (V (.inl (.inl (.inr j))))
  extra : ∀ j, Offered (extraEligible j) (A.out j.val.1 j.val.2) (V (.inl (.inr j)))
  dormant : ∀ j, Offered (dormantEligible j) 0 (V (.inr j))

theorem Catalog.place {V : Request Z a A → Demand} (hc : Catalog Z a A V)
    (hh : Nonempty Z.Selection) (hf : ∀ H : Z.Selection, H.CompatibleFar a)
    (he : ∀ H : Z.Selection, A.Valid H)
    (hn : ∀ H : Z.Selection, Cheap.Vacant ((he H).extended (hf H))) :
    ∃ (H : Z.Selection) (W : Destinations A a) (B : Dormancy L),
      Realizes (B.expand (W.plan (hf H) (he H)) (hn H)) V := by
  obtain ⟨H,hr⟩ := assign_regular hh (V:=fun j => V (.inl (.inl (.inl j)))) hc.primary
  obtain ⟨W,hf',he'⟩ := assign_supplement (hf H) (he H)
    (U:=fun j => V (.inl (.inl (.inr j)))) (V:=fun j => V (.inl (.inr j))) hc.far hc.extra
  obtain ⟨B,hb⟩ := assign_dormant (V:=fun j => V (.inr j)) hc.dormant
  refine ⟨H,W,B,?_⟩
  rintro (((j|j)|j)|j)
  · exact hr j
  · exact hf' j
  · exact he' j
  exact hb j

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.Layout.install
#print axioms Reservations.Paper.Attach.Catalog.place
