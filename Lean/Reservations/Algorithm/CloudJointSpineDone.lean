import CloudJointStatic
import CloudJointProbePanel
import CloudJointProbeTime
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
  {code : ℤ ↪ ℕ} {D : Paper.Cable.PathBoard.Plan}

structure PlanSpec (code : ℤ ↪ ℕ) (b : Paper.Cable.PathBoard.Plan) : Prop where
  base : Copies W.baseTree.val b.1
  bands : ∀ r ∈ b.2.1, ∃ j, ForestAt L T 0.025 code j r
  cover : ∀ i ∈ S, ∃ r ∈ b.2.1, ForestAt L T 0.025 code (L.site i).level r
  items : ∃ r, (∀ j, Batch.Network.Initial W code (H.batch.keep j) (r j)) ∧
    b.2.2.1 = (descending H.batch.sitesᶜ.card H.batch.sitesᶜ.card).map r
  probes : ∃ p, Surveyed H.batch full code F p b.2.2.2 ∧ LabelsAt H.batch full p

variable (ok : H.PlanSpec full F code D)

include ok in
theorem dispatch_valid (s : History) :
    (H.splitTrees full hT cuts F own).InputAt (Paper.Cable.read H.batch.sites.card s)
      (Paper.Cable.PathBoard.dispatch D s) := by
  let v := Paper.Cable.read H.batch.sites.card s
  let active := liveWires D.2.2.2 s
  let selected := liveProbes D.2.2.2 s
  obtain ⟨p,survey,labels⟩ := ok.probes
  have valid := H.batch.valid full (H.apart full) v
  have graph (r : Strip) (j : ℤ) (f : ForestAt L T 0.025 code j r) :
      Presents L T (H.batch.active v) (H.batch.ext full) 0.025
        ((H.splitTrees full hT cuts F own).prior (H.batch.active v)) j
        (panel active selected r) :=
    ⟨survey.strip hT valid j r f.level,f.vertices,f.top,f.base⟩
  refine ⟨ok.base,?_,?_,?_,?_⟩
  · intro b hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    obtain ⟨j,f⟩ := ok.bands r hr
    exact ⟨j,graph r j f⟩
  · intro i hi
    obtain ⟨r,hr,f⟩ := ok.cover i (H.batch.active_sub v hi)
    exact ⟨panel active selected r,List.mem_map.mpr ⟨r,hr,rfl⟩,graph r _ f⟩
  · obtain ⟨r,items,list⟩ := ok.items
    refine ⟨fun j => issue active (r j),?_,?_⟩
    · intro j
      have item := items j
      refine ⟨item.principal,item.mate,item.primary,?_⟩
      intro secondary
      obtain ⟨rank,level,scene,pre⟩ := item.secondary secondary
      have ctx : Market.Context L (H.batch.keep j) (query active (r j)) :=
        ⟨scene.size,scene.costs,scene.masses,scene.top,scene.left,scene.right,scene.rest⟩
      exact Market.district_spec ctx valid (survey.wire.prefix s rank level pre)
    simp only [Paper.Cable.PathBoard.dispatch,list,List.map_map,Function.comp_def,active,liveWires]
  · refine ⟨_,survey.faces hT valid (H.splitTrees full hT cuts F own) labels (fun _ => rfl),?_⟩
    simp only [Paper.Cable.PathBoard.dispatch,survey.all,List.map_map,Function.comp_def,liveWires]

include ok in
theorem spine_machine (stay : ∀ i ∈ S, Stayed L i)
    (hc : IsMetric c) (hn : 2 ≤ n) (unit : lpCost c x = 1) :
    let N := H.splitTrees full hT cuts F own
    let ans := Paper.Cable.PathBoard.run D
    let v := Paper.Cable.read H.batch.sites.card ans.1
    let kit := ((N.play hT).certified v)
    ans.1.length = H.batch.sites.card ∧ Copies (copies univ kit.kept) ans.2 ∧
    kit.orders.decisions kit.kept ∧ TourAt c (N.replayPrice hT v) ∧
      N.replayPrice hT v ≤ Batch.Network.priceCap W (∑ i ∈ S, pay i) := by
  have count : D.2.2.2.length = H.batch.sites.card := by
    obtain ⟨p,survey,_⟩ := ok.probes
    rw [survey.all,List.length_map,List.length_finRange]
  refine (H.splitTrees full hT cuts F own).dispatched (pay:=pay) hT hc hn unit
    (fun b : Paper.Cable.PathBoard.Plan => b.2.2.2.length)
    (fun q => Paper.Cable.PathBoard.dispatch q.1 q.2) D count
    (fun t _ => H.dispatch_valid full hT cuts F own ok t) ?_
  exact fun A _ => H.settled_fee hc hT stay (H.testedSites full F A)

include hT cuts own ok in
theorem spine_cap (stay : ∀ i ∈ S, Stayed L i)
    (hc : IsMetric c) (hn : 2 ≤ n) (unit : lpCost c x = 1) :
    TourAt c (Batch.Network.priceCap W (∑ i ∈ S, pay i)) := by
  obtain ⟨_,_,_,tour,bound⟩ := H.spine_machine full hT cuts F own ok stay hc hn unit
  exact tour.mono bound

end Reservations.Manuscript.Sparse.Shore.Quoted
#print axioms Reservations.Manuscript.Sparse.Shore.Quoted.spine_machine
#print axioms Reservations.Manuscript.Sparse.Shore.Quoted.spine_cap
#print axioms Reservations.Paper.Cable.PathBoard.run_poly
