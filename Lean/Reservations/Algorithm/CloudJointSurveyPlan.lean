import CloudJointSpineDone
import CloudJointGatherRowsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Simultaneous parity, path and quotient choices

The input of a spine batch has one fixed probe per connector.
The algorithm recomputes its side and prerequisite, the forest
exchange and quotient purchases at every history in the parity pass. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore.Quoted
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly Discount.Cutoff Triangle
open Paper.Cable Paper.Cable.Board Paper.Cable.PathBoard
open Batch.Network
set_option maxHeartbeats 1180000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {S : Finset (Fin L.m)} {pay : Fin L.m → ℝ}
  (H : Quoted W pay S) (full : ∀ R, (L.localPlan R).Full)
  (hT : Bands.Greedy L.priorityKey T)
  (cuts : PathCuts L T S) (F : Finset (Fin L.m))
  (own : ∀ i ∈ S, PrimaryOwn L F i)
  {code : ℤ ↪ ℕ} {D : Roster}

structure RosterSpec (code : ℤ ↪ ℕ) (b : Roster) : Prop where
  base : Copies W.baseTree.val b.2.1
  items : ∃ r, (∀ j, Batch.Network.Initial W code (H.batch.keep j) (r j)) ∧
    b.2.2.1 = (descending H.batch.sitesᶜ.card H.batch.sitesᶜ.card).map r
  stations : ∃ p, SurveyInput H.batch full code F b.1 p b.2.2.2 ∧
      LabelsAt H.batch full (fun j => survey b.1 b.2.2.2 (p j))

variable (ok : H.RosterSpec full F code D)

include hT ok in
theorem prepare_valid : H.PlanSpec full F code (preparePlan D) := by
  obtain ⟨p,data,labels⟩ := ok.stations
  have strip (j) : ForestAt L T 0.025 code (L.site (H.batch.pick j)).level (p j).2.1 :=
    ⟨data.lev j,data.size j,data.top j,data.base j⟩
  have hit (j) : (p j).2.1 ∈ (preparePlan D).2.1 := by
    refine List.mem_map.mpr ⟨p j,?_,rfl⟩
    rw [data.all]
    exact List.mem_map.mpr ⟨j,by simp,rfl⟩
  refine ⟨ok.base,?_,?_,ok.items,_,data.surveyed hT,labels⟩
  · intro r hr
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    rw [data.all] at hw
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
    exact ⟨_,strip j⟩
  intro i hi
  change i ∈ H.batch.sites at hi
  rw [←H.batch.image] at hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact ⟨_,hit j,strip j⟩

include ok in
theorem roster_machine (stay : ∀ i ∈ S, Stayed L i)
    (hc : IsMetric c) (hn : 2 ≤ n) (unit : lpCost c x = 1) :
    let N := H.splitTrees full hT cuts F own
    let ans := Paper.Cable.PathBoard.runRoster D
    let v := Paper.Cable.read H.batch.sites.card ans.1
    let kit := ((N.play hT).certified v)
    ans.1.length = H.batch.sites.card ∧ Copies (copies univ kit.kept) ans.2 ∧
    kit.orders.decisions kit.kept ∧ TourAt c (N.replayPrice hT v) ∧
      N.replayPrice hT v ≤ Batch.Network.priceCap W (∑ i ∈ S, pay i) :=
  H.spine_machine full hT cuts F own (H.prepare_valid full hT F ok) stay hc hn unit

end Reservations.Manuscript.Sparse.Shore.Quoted
#print axioms Reservations.Manuscript.Sparse.Shore.Quoted.roster_machine
#print axioms Reservations.Paper.Cable.PathBoard.runRoster_poly
