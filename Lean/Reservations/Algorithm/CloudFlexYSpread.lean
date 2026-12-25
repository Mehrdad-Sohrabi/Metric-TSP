import CloudFlexYFree
import CloudFlexCheap
import Reservations.SpokeAdvanceCheapPlan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Recognizing the diffuse cheap-contact case

The three cardinality lower bounds in CheapestSpread already follow
from its small deficit and light-link inequalities. The binary routine
therefore performs the two universal scans and an edge test.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
set_option maxHeartbeats 2400000
set_option maxRecDepth 9300

def smallest (g : Evaluation) (K : Cells) :=
  let d := missing g false
  shareTest g K && (opened g && (decide (Column.theta < d) && (decide (d < 0.38) &&
    (decide (difference g < 0.011) && (decide (topExcess g < 0.084) &&
      decide (trialRate g < Column.f + 0.00057))))))

def loadAt (g : Evaluation) (V : Cell) :=
  link g.1 (g.2.1.1.1,V) + link g.1 (g.2.1.1.2,V)

def shortfall (g : Evaluation) :=
  2 * (1 + trialRate g) + excess g g.2.1.1.1 + excess g g.2.1.1.2 -
    ((distinctCells g.1.1.1 g.2.2.2).map (loadAt g)).sum

def lightFrom (g : Evaluation) (U : Cell) :=
  !(sees g.2.2.2 fun V => decide (0.041 - shortfall g ≤ link g.1 (U,V)))

def diffuse (g : Evaluation) (K : Cells) :=
  smallest g K && (decide (shortfall g < 0.039) &&
    (lightFrom g g.2.1.1.1 && lightFrom g g.2.1.1.2))

def dormantSign (g : Evaluation) (K : Cells) :=
  diffuse g K && sees g.2.2.2 fun V => cheapArc g.1 (g.2.1.1.1,V)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation} {K : Cells}
local notation "𝕢" => L.localPlan (L.site i)
local notation "𝕤" => L.step i

theorem smallest_class (L : d.Schedules hx) (i : Fin L.m) :
    cheapestClass L i ↔ sideSharing L i ∧ openPrimary L i ∧
      (Column.theta:ℝ) < shortLoss L i ∧ shortLoss L i < 0.38 ∧
      mateDifference x (L.step i) < 0.011 ∧ largeEx L i < 0.084 ∧
      (L.trial i).z < (Column.f:ℝ) + 0.00057 := by
  constructor
  · exact fun h => ⟨cheapest_sharing h,h.2.1,h.2.2.2⟩
  exact fun h => ⟨h.1.1,h.2.1,h.1.2.1,h.2.2⟩

namespace Snapshot
variable (h : Snapshot L i g)
include h

theorem short_eq : (missing g false : ℝ) = shortLoss L i := by
  rw [h.missing_eq]
  simp [Sign.corner,missingAt]

theorem smallest_iff (hk : reads (n+1) K = (𝕢).contributes)
    (rule : FirstOwner L) (rx : RationalData x) :
    smallest g K = true ↔ cheapestClass L i := by
  simp only [smallest,Bool.and_eq_true,h.shareTest_iff hk rule rx,h.opened_iff,
    decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),h.top_eq,h.short_eq,h.difference_eq,
    h.trialRate_eq,smallest_class,Rat.cast_add]
  norm_num

theorem loadAt_eq (U : Cell) : (loadAt g U:ℝ) = (L.site i).load (𝕤) (members (n+1) U) := by
  simp only [loadAt,Rat.cast_add,h.arc_amount,h.atStep.first,h.atStep.second,Region.load]

theorem shortfall_eq (hp : (𝕤).increase (L.site i) = 0) :
    (shortfall g:ℝ) = (𝕢).deficit (𝕤) := by
  have sum := distinct_sums g.2.2.2 h.final (loadAt g) ((L.site i).load (𝕤)) (fun U _ => h.loadAt_eq U)
  rw [shortfall,Rat.cast_sub,Rat.cast_add,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_add,
    Rat.cast_one,h.trialRate_eq,h.excess_eq,h.excess_eq,h.atStep.first,h.atStep.second,h.size,
    sum,Region.Schedule.deficit,ite_eq_left hp,mul_zero,add_zero]
  rfl

theorem lightFrom_iff (hp : (𝕤).increase (L.site i) = 0) (U : Cell) :
    lightFrom g U = true ↔ ∀ V ∈ (𝕢).final,
      (L.site i).link (members (n+1) U) V < 0.041 - (𝕢).deficit (𝕤) := by
  rw [lightFrom,all_pass]
  have test (V : Cell) : ¬ decide (0.041 - shortfall g ≤ link g.1 (U,V)) = true ↔
      (L.site i).link (members (n+1) U) (members (n+1) V) < 0.041 - (𝕢).deficit (𝕤) := by
    rw [decide_eq_true_eq,not_le,← Rat.cast_lt (K:=ℝ),h.arc_amount,Rat.cast_sub,h.shortfall_eq hp]
    norm_num
  simp only [test,← h.final,List.mem_toFinset,List.mem_map]
  constructor
  · rintro test _ ⟨V,hv,rfl⟩
    exact test V hv
  exact fun all V hv => all _ ⟨V,hv,rfl⟩

theorem diffuse_iff (hk : reads (n+1) K = (𝕢).contributes)
    (rule : FirstOwner L) (rx : RationalData x) :
    diffuse g K = true ↔ CheapestSpread L i := by
  rw [diffuse,Bool.and_eq_true,h.smallest_iff hk rule rx]
  by_cases primary : cheapestClass L i
  · have hp : (𝕤).increase (L.site i) = 0 := primary.2.1.1
    have test : shortfall g < 0.039 ↔ (𝕢).deficit (𝕤) < 0.039 := by
      rw [← Rat.cast_lt (K:=ℝ),h.shortfall_eq hp]
      norm_num
    rw [and_iff_right primary,Bool.and_eq_true,decide_eq_true_eq,test,Bool.and_eq_true,
      h.lightFrom_iff hp,h.lightFrom_iff hp,h.atStep.first,h.atStep.second]
    constructor
    · rintro ⟨small,u,v⟩
      have light : ∀ U ∈ (𝕤).ends, ∀ V ∈ (𝕢).final,
          (L.site i).link U V < 0.041 - (𝕢).deficit (𝕤) := by
        intro U hu
        rcases mem_insert.mp hu with rfl|hv
        · exact u
        rw [mem_singleton.mp hv]
        exact v
      obtain ⟨left,right,size⟩ := (𝕢).diffuse_contacts hx (L.in_plan i) hp
        (L.valid i).2.2.2 small.le light
      exact ⟨primary,small,light,left,right,size⟩
    exact fun t => ⟨t.small,t.light _ (mem_insert_self ..),
      t.light _ (mem_insert_of_mem (mem_singleton_self _))⟩
  exact iff_of_false (fun t => primary t.1) (fun t => primary t.primary)

theorem dormantSign_iff (hk : reads (n+1) K = (𝕢).contributes)
    (rule : FirstOwner L) (rx : RationalData x) :
    dormantSign g K = true ↔ Cheap.support L i := by
  simp only [dormantSign,Bool.and_eq_true,h.diffuse_iff hk rule rx,sees_iff,
    h.cheapArc_iff,h.atStep.first,Cheap.support]
  apply and_congr_right
  intro _
  rw [← h.final]
  simp only [List.mem_toFinset,List.mem_map]
  constructor
  · exact fun ⟨V,hv,ok⟩ => ⟨_,⟨V,hv,rfl⟩,ok⟩
  rintro ⟨_,⟨V,hv,rfl⟩,ok⟩
  exact ⟨V,hv,ok⟩

end Snapshot
end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Snapshot.dormantSign_iff

