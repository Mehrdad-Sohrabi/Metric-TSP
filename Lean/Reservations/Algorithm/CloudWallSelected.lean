import CloudWallSiteTime
import CloudFlexHighTime
import CloudFlexWalkRecordsTime
import CloudWallPremium
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Test exactly the active high-rate sites and recover all children
whose large-end increment is positive. -/
namespace Reservations.Paper.Due
open TSPGap Finset RecursiveTSP RecursiveTSP.Price Bands.Schedules Spokes
open Assembly Flex Flex.Measure SmallCut
set_option maxHeartbeats 1500000
set_option maxRecDepth 9500

def forecast (g : Evaluation) :=
  Sites.spokeLine (trialRate g) (primaryExcess g + secondaryExcess g)

def selected (g : Evaluation) :=
  tall g && (decide (0.61 ≤ trialRate g) && (decide (trialRate g ≤ 0.70) &&
    decide (0 < forecast g)))

def fundedChild (g : Evaluation) (K : Cells) (U : Cell) :=
  highTarget g K U && decide (0 < largePart g U)

def charged (G : List Evaluation) (g : Evaluation) :=
  let K := activeAt (locations G) g
  K.filter (fundedChild g K)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation} {G : List Evaluation}
  {U : Cell} {K : Cells}
namespace Valid
variable (v : Snapshot L i g) (rx : RationalData x)
include v

theorem forecast_eq : (forecast g:ℝ) = Discount.spokeSaving L rx i := by
  have z : trialRate g = exactRate L rx i :=
    Rat.cast_injective (α:=ℝ) (v.trialRate_eq.trans (exactRate_cast L rx i).symm)
  have e : primaryExcess g + secondaryExcess g = exactSmall L rx i + exactLarge L rx i :=
    Rat.cast_injective (α:=ℝ) ((exBoth v).trans (exactTotal_cast L rx i).symm)
  rw [forecast,z,e]
  rfl

theorem selected_iff : selected g = true ↔ i ∈ Discount.activeSpokes L rx := by
  simp only [selected,Bool.and_eq_true,decide_eq_true_eq,v.tall_iff,Discount.activeSpokes,
    mem_filter,mem_univ,true_and]
  rw [← Rat.cast_le (K:=ℝ),← Rat.cast_le (K:=ℝ),← Rat.cast_lt (K:=ℝ),v.trialRate_eq,
    forecast_eq v rx]
  norm_num

theorem fundedChild_iff
    (hk : reads (n+1) K = (L.localPlan (L.site i)).contributes) (U : Cell) :
    fundedChild g K U = true ↔ members (n+1) U ∈ Discount.children L i := by
  rw [fundedChild,Bool.and_eq_true,v.highTarget_iff hk,Discount.children,mem_filter]
  refine and_congr_right fun h => ?_
  rw [decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),Rat.cast_zero,v.largePart_eq
    (mem_filter.mp (mem_filter.mp h).1).1]
  rfl

theorem charged_eq (hs : Summaries L G) :
    reads (n+1) (charged G g) = Discount.children L i := by
  let K := activeAt (locations G) g
  have hk := v.activeAt hs
  ext V
  rw [reads_iff]
  constructor
  · rintro ⟨U,m,rfl⟩
    exact (fundedChild_iff v hk U).mp (List.mem_filter.mp m).2
  intro h
  have hv : V ∈ reads (n+1) K := hk.symm ▸ (Discount.members L h).1
  obtain ⟨U,u,rfl⟩ := reads_iff.mp hv
  exact ⟨U,List.mem_filter.mpr ⟨u,(fundedChild_iff v hk U).mpr h⟩,rfl⟩

end Valid
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Valid.selected_iff
#print axioms Reservations.Paper.Due.Valid.charged_eq
