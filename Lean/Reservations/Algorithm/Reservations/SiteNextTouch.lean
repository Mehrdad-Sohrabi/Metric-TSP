import Reservations.SiteNextRemaining
import Reservations.SiteOtherComponent
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Charging every component reached by the selected spokes (§11)

Count distinct original components touched by a cheap contact, including
contacts not chosen by the spoke forest. Every touched nonprincipal
component belongs to the same old component as the principal one.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
open Bands.Region.Step Bands.Residual
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ}
  {D E : Finset (Piece n)} {e : Label n} {i : Fin L.m} {V : Piece n}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (W : Realized L T)

def reachedBlocks (i : Fin L.m) : Finset (Finset (Piece n)) :=
  univ.filter fun D => L.Block i D ∧ touched J A h i D

def otherBlocks (i : Fin L.m) := (reachedBlocks (h:=h) J A i).erase (L.step i).C

omit [NeZero n] in
theorem blocked (hit : D ∈ reachedBlocks (h:=h) J A i) :
    L.Block i D ∧ touched J A h i D := (mem_filter.mp hit).2

omit [NeZero n] in
theorem reaches_old (hit : D ∈ reachedBlocks (h:=h) J A i) :
    D ∈ clusters (L.site i).graph (L.step i).rest ∧
    previous (L.site i) (L.step i) D = previous (L.site i) (L.step i) (L.step i).C := by
  obtain ⟨block,j,_,V,inside,mem,_⟩ := blocked J A hit
  have site := ((A j).P.mem_contacts.mp mem).1
  have edge : (L.site i).graph.Adj ((A j).P.B i) V :=
    ⟨(end_separate ((A j).P.ends i site).mem.2 (block.sub inside)).1,
      (A j).P.adjacent i site V ((A j).P.mem_contacts.mp mem).2⟩
  have hs := block.sub inside
  have eq : D = cluster (L.site i).graph (L.step i).rest V := by
      obtain ⟨u,_,rfl⟩ := block
      exact cluster_eq inside
  rw [eq]
  exact ⟨mem_image_of_mem _ hs,(L.avail i).previous_touch hs ((A j).P.ends i site).mem.2 edge⟩

omit [NeZero n] in
theorem secondary_count (i : Fin L.m) :
    (otherBlocks (h:=h) J A i).card ≤ (L.step i).increase (L.site i) := by
  let R := L.site i
  let s := L.step i
  let O := otherBlocks (h:=h) J A i
  let X := clusters R.graph s.rest
  let f := previous R s
  have sub : O ⊆ X := fun _ hd => (reaches_old J A (mem_erase.mp hd).2).1
  have p : s.C ∈ X := by
    obtain ⟨u,hu,eq⟩ := L.primary i
    change (L.step i).C ∈ X
    rw [eq]
    exact mem_image_of_mem _ hu
  have keep : s.C ∈ X \ O := mem_sdiff.mpr ⟨p,notMem_erase _ _⟩
  have eq : (X \ O).image f = X.image f := by
    refine Subset.antisymm (image_mono _ sdiff_subset) ?_
    intro b hb
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hb
    by_cases hit : D ∈ O
    · exact mem_image.mpr ⟨_,keep,(reaches_old J A (mem_erase.mp hit).2).2.symm⟩
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hD,hit⟩)
  have a : (X.image f).card ≤ (X \ O).card := eq ▸ card_image_le
  change ((clusters R.graph s.rest).image (previous R s)).card ≤ (X \ O).card at a
  rw [(L.avail i).previous_image] at a
  have b : (X \ O).card + O.card = X.card := card_sdiff_add_card_eq_card sub
  have k : X.card = (clusters R.graph s.live).card + s.increase R := (L.avail i).count
  change (clusters R.graph s.live).card ≤ (X \ O).card at a
  change O.card ≤ s.increase R
  omega

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.secondary_count
