import CloudFlexXNarrow
import Reservations.SpokeAdvanceWitnessPoint
import Reservations.SiteSecondaryReady
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# A strict load test for a paid witness

At a deletion with one secondary component, a chosen witness outside
the principal component is unique. Its load, clipped at one, equals
the credit. Thus a paid witness has load strictly between zero and one.
The unique outside neighbour can be found by comparing child labels
directly, without selecting a component representative.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Grid Bands Bands.Residual
open SmallCut MetricTSP Assembly Bands.Region.Schedule
set_option maxHeartbeats 2100000
set_option maxRecDepth 8800

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {w : Fin L.m → ℝ} {U : Piece (n+1)}

local notation "𝕢" => L.localPlan (L.site i)
local notation "𝕤" => L.step i
local notation "𝕣" => L.site i

theorem credit_clip (one : (𝕤).increase (𝕣) = 1)
    (hm : U ∈ (𝕢).allWitnesses.chosen (𝕤) \ (𝕤).C) :
    (𝕢).sideCredit (𝕤) = min 1 ((𝕣).load (𝕤) U) := by
  have cap := (𝕢).allWitnesses.occupied_free_count (L.in_plan i)
  rw [one] at cap
  have pos := card_pos.mpr (show ((𝕢).allWitnesses.chosen (𝕤) \ (𝕤).C).Nonempty from ⟨_,hm⟩)
  have empty : (𝕢).allWitnesses.freeSides (𝕤) = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨V,eq⟩ := card_eq_one.mp
    (show ((𝕢).allWitnesses.chosen (𝕤) \ (𝕤).C).card = 1 by omega)
  rw [eq,mem_singleton] at hm
  rw [Region.Schedule.sideCredit,SiteWitnesses.credit,ite_eq_right (show (𝕤).increase (𝕣) ≠ 0 by omega),
    ite_eq_right (not_nonempty_iff_eq_empty.mpr empty),
    (𝕢).allWitnesses.supported_sum (L.in_plan i) empty,eq,sum_singleton,hm]

def witnessPoint (L : d.Schedules hx) (i : Fin L.m) (U : Piece (n+1)) :=
  U ∈ (L.localPlan (L.site i)).final ∧
  beyond (L.site i) (L.step i) U ∧
  (∀ B, beyond (L.site i) (L.step i) B → B = U) ∧
  (¬ ∃ A, (L.localPlan (L.site i)).Safe U A) ∧
  0 < (L.site i).load (L.step i) U ∧ (L.site i).load (L.step i) U < 1

theorem point_chosen (hp : witnessPoint L i U) :
    U ∈ (𝕢).allWitnesses.chosen (𝕤) \ (𝕤).C := by
  obtain ⟨hf,⟨_,hn,Y,hy,he⟩,only,notSafe,_⟩ := hp
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(𝕢).witnesses_mem.mpr
    ⟨hf,⟨Y,hy,he.symm⟩,?_⟩,notSafe⟩,hn⟩
  intro B hb V hv adj
  have rest := (mem_cluster.mp hb).1
  apply only B
  refine ⟨rest,fun bc => hn ?_,V,hv,adj.symm⟩
  rw [Region.Step.cluster_at (L.avail i).principal bc,← cluster_eq hb]
  exact cluster_self _ ((𝕢).after _ (L.in_plan i) hf)

theorem chosen_point (one : (𝕤).increase (𝕣) = 1) (weak : (𝕢).sideCredit (𝕤) < 1)
    (hm : U ∈ (𝕢).allWitnesses.chosen (𝕤) \ (𝕤).C)
    (pos : 0 < (𝕣).load (𝕤) U) : witnessPoint L i U := by
  have side := mem_sdiff.mp hm
  have chosen := (𝕢).allWitnesses.valid _ (L.in_plan i) _ side.1
  have rest := (𝕢).after _ (L.in_plan i) chosen.inFinal
  obtain ⟨Y,hy,he⟩ := chosen.contact
  refine ⟨chosen.inFinal,⟨rest,side.2,Y,hy,he.symm⟩,?_,
    (𝕢).allWitnesses.unprotected _ (L.in_plan i) _ side.1,pos,?_⟩
  · rintro B ⟨br,bn,V,hv,adj⟩
    exact (𝕢).weak_contact_unique (L.in_plan i) one weak br bn hv adj.symm rest side.2 hy he
  rw [credit_clip one hm] at weak
  exact (min_lt_iff.mp weak).resolve_left (lt_irrefl _)

theorem witness_criterion (hw : WitnessDirections L w) :
    0 < w i ↔ firstSecondary L i ∧ (𝕤).increase (𝕣) = 1 ∧
      mateDifference x (𝕤) ≤ (L.trial i).z ∧ ∃ U, witnessPoint L i U := by
  constructor
  · intro pos
    have act : firstSecondary L i ∧ (𝕢).needsWitness (𝕤) :=
      Classical.byContradiction fun hn => pos.ne ((hw i).2 hn).symm
    obtain ⟨hs,weak,one,mate⟩ := act
    refine ⟨hs,one,mate,?_⟩
    rcases ((hw i).1 ⟨hs,weak,one,mate⟩).1 with ⟨eq,_⟩|⟨A,_,_,_,hm,_,eq,_⟩
    · exact (pos.ne eq.symm).elim
    refine ⟨A.V,chosen_point one weak hm ?_⟩
    rw [eq,lt_max_iff] at pos
    rw [Region.load]
    rcases pos with p|p
    · exact add_pos_of_pos_of_nonneg p ((𝕣).link_nn hx _ _)
    exact add_pos_of_nonneg_of_pos ((𝕣).link_nn hx _ _) p
  rintro ⟨hs,one,mate,U,hp⟩
  have eq := credit_clip one (point_chosen hp)
  obtain ⟨_,_,_,_,pos,lt⟩ := hp
  rw [min_eq_right lt.le] at eq
  have bound := ((hw i).1 ⟨hs,eq.trans_lt lt,one,mate⟩).2
  rw [eq] at bound
  exact (half_pos pos).trans_le bound

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.witness_criterion

