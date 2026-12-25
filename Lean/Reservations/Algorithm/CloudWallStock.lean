import CloudWallEntry
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Active contacts occur exactly once across all the selected bands. -/
noncomputable section
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly.Discount.Cutoff Flex Flex.Measure SmallCut Cable Cable.OldRows
open Spokes
open scoped Classical
set_option maxHeartbeats 1350000
set_option maxRecDepth 10800

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {b : Trial} {rx : RationalData x} {h : ℝ} {s : OldRows.Sample}
  {i : Fin L.m} {j : ℤ} {U : Cell} {A : Board L j} {e : Edge L}
  {hh : h ∈ Set.Ioc 0 0.07204}

def ticket (m : ℕ) (a : Entry) := (a.1.1.2.1,members m a.2.1.1)

structure Stock (J : Finset ℤ) (B : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
    (E : List Entry) : Prop where
  sound : ∀ a ∈ E, ∃ j ∈ J, ∃ e, Fits (B j) hh e a
  complete : ∀ j ∈ J, ∀ e ∈ (B j).P.contacts, ∃ a ∈ E, Fits (B j) hh e a
  unique : (E.map (ticket (n+1))).Nodup

attribute [local irreducible] atRow charged selected arranged OldRows.sequence
attribute [local irreducible] limit largePart fee ask pioneer PathBoard.span OldRows.lower

theorem tickets_nodup (ok : OldRows.Good W b.1) :
    ((entries b).map (ticket (n+1))).Nodup := by
  obtain ⟨m,eq,atS⟩ := ok.table.listing.listing
  let kids i := (actual b (m i)).map (members (n+1))
  have read : ((entries b).map (ticket (n+1))) =
      (List.finRange L.m).flatMap fun i => (kids i).map (Prod.mk i.val) := by
    rw [entries,eq,List.map_flatMap,List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    simp only [Function.comp_apply,List.map_map,kids]
    apply List.map_congr_left
    intro U _
    exact Prod.ext (atS i).rank rfl
  rw [read]
  refine List.nodup_flatMap.mpr ⟨?_,?_⟩
  · intro i _
    apply List.Nodup.map (fun a b h => (Prod.mk.inj h).2)
    unfold kids actual
    simp only [ok.count]
    split
    · exact (distinct_spec _ _ [] (by simp)).1
    simp
  exact (List.nodup_finRange _).imp fun {i j} ne e hi hj => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,_,eq⟩ := List.mem_map.mp hj
    exact ne (Fin.ext (Prod.mk.inj eq).1.symm)

theorem entries_spec (ok : OldRows.Good W b.1) (hc : IsMetric c)
    (full : ∀ R, (L.localPlan R).Full) (hh : h ∈ Set.Ioc 0 0.07204)
    (sim : Simulates d (Assembly.Discount.levels L rx) h b.2) :
    Stock (Assembly.Discount.levels L rx) (board L rx full) hh (entries b) := by
  obtain ⟨m,eq,atS⟩ := ok.table.listing.listing
  refine ⟨?_,?_,tickets_nodup ok⟩
  · intro a ha
    obtain ⟨s,hs,ha⟩ := List.mem_flatMap.mp ha
    rw [eq] at hs
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ha
    have hi := ((actual_iff ok (atS i) rx _).mp (reads_iff.mpr ⟨_,hu,rfl⟩)).1
    exact ⟨_,mem_image_of_mem _ hi,_,form_spec ok (atS i) hc full hh sim hu⟩
  intro j _ e he
  obtain ⟨site,child⟩ := (board L rx full j).P.mem_contacts.mp he
  obtain ⟨hi,lev⟩ := mem_filter.mp site
  change (L.site e.1).level = j at lev
  subst j
  obtain ⟨U,hu,eqU⟩ := reads_iff.mp ((actual_iff ok (atS e.1) rx e.2).mpr ⟨hi,child⟩)
  have ha : m e.1 ∈ sequence b.1.2 := by rw [eq];exact List.mem_map_of_mem (List.mem_finRange _)
  refine ⟨_,List.mem_flatMap.mpr ⟨_,ha,List.mem_map_of_mem hu⟩,?_⟩
  have w := form_spec ok (atS e.1) hc full hh sim hu
  rw [eqU] at w
  exact w
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.entries_spec
