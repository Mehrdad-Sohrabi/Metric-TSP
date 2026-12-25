import CloudFlexMarkBuild
import CloudFlexMarkChosen
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Producing the submitted marker bid from the near-site list -/
namespace Reservations.Paper.Cable.Fresh
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly Assembly.Discount.Cutoff Marker Flex OldRows
open Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Manuscript.Sparse Manuscript.Sparse.Shore
set_option maxHeartbeats 2000000
set_option maxRecDepth 11600

def cache (b : OldRows.Layout) := (OldRows.active b).map (materialize (OldRows.initial b))
def portfolioData (b : OldRows.Layout) : OldRows.Layout × Rows :=
  let n := b.1.1.1
  let A := cache b
  ((b.1,selected n A,b.2.2),displaced n b.2.2.length A)

def setup (b : OldRows.Layout) := OldRows.buildMarker (portfolioData b)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {path : Fin L.m → Labels (n+1)} {S : Finset (Fin L.m)}
  {code : ℤ ↪ ℕ} {b : OldRows.Layout} {pay : Fin L.m → ℝ}

theorem cache_spec (R : Lifted.Portfolio W S 0.025 path)
    (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (ok : Recorded W code S b) : Reads R (cache b) := by
  let B : Batch W := ⟨S,fun i hi => (R.obs _ hi).good⟩
  obtain ⟨a,eq,known⟩ := ok.active_spec (B:=B)
  have read (j) : ForSite R (B.pick j) (B.mem j) (materialize (OldRows.initial b) (a j)) :=
    materialize_spec R hT full ok.initial_spec (B.mem j) (known j)
  rw [cache,eq,List.map_map]
  constructor
  · intro t ht
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨_,B.mem j,read j⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp (show i ∈ univ.image B.pick by rw [B.image];exact hi)
  exact ⟨_,List.mem_map_of_mem (by simp),read j⟩

theorem setup_spec (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (P : Manuscript.Sparse.Prices W pay)
    (ok : Recorded W code (nearSites L pay) b) :
    ∃ M : MarkerInput W pay, ∃ p old r,
      MarkerBuild.RowsAt M.pick.selection code (setup b) p old r := by
  obtain ⟨M⟩ := marker_input hc hT full P
  have off : M.R.Outside := fun i hi own =>
    (near_eligible hi).2 (focus_of_own hc hT P (near_eligible hi).1
      (mem_insert_of_mem (mem_singleton_self _)) (M.R.obs i hi).Y own)
  obtain ⟨w,sel,edges⟩ := generate M.R (cache_spec M.R hT full ok) hT full off
  obtain ⟨a,eq,known⟩ := ok.listed
  have size : b.2.2.length = L.m := by simp [eq]
  have recs : Recorded W code w.pick.selection.sites
      (b.1,selected (n+1) (cache b),b.2.2) :=
    ⟨ok.count,ok.cost,ok.mass,ok.tree,sel,ok.listed⟩
  refine ⟨w,?_⟩
  simp only [setup,portfolioData,ok.count,size]
  exact recs.marked edges

end
end Reservations.Paper.Cable.Fresh
#print axioms Reservations.Paper.Cable.Fresh.setup_spec

