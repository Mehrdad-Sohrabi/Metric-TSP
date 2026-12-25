import CloudJointEvaluated
import CloudJointWire
import CloudJointBoardTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Static bridge inputs

A bridge uses the entire top forest as its prerequisite and the same
side rule at every activation. In this case a single board supplies
the whole computation, including all history-dependent purchases. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch.Network
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Paper.Cable Paper.Cable.Board

set_option maxHeartbeats 1120000
set_option maxRecDepth 9200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full} {h : ℝ}
  {pay : Fin L.m → ℝ} (N : B.Network full h) (hT : Bands.Greedy L.priorityKey T)
  {a : Fin B.sites.card → Action} {D : Paper.Cable.Board.Board} {s : History}
  {code : ℤ ↪ ℕ}

structure Initial (W : Realized L T) (code : ℤ ↪ ℕ) (i : Fin L.m) (r : Item) : Prop where
  principal : r.2.1.1 = true ↔ L.Principal i
  mate : Names (W.plan.a i) r.2.1.2.2.1
  primary : L.Principal i → Side (L.U i) r.2.1.2.1 ∧ Names (W.plan.b i) r.2.1.2.2.2
  secondary : ¬L.Principal i → r.1.1 = i.val ∧ r.1.2 = code (L.site i).level ∧
    Market.Context L i r.2.2 ∧ Records (L.pre i) r.2.2.2.2

structure ForestAt (L : d.Schedules hx) (T : Labels (n+1)) (h : ℝ) (code : ℤ ↪ ℕ)
    (j : ℤ) (r : Strip) : Prop where
  level : r.1 = code j
  vertices : r.2.1.1.length = n+1
  top : Records (T ∩ L.lowPrefix (d.s (j+1))) r.2.1.2
  base : Records (T ∩ L.lowPrefix (ceiling d j h)) r.2.2

structure BoardSpec (code : ℤ ↪ ℕ) (b : Paper.Cable.Board.Board) : Prop where
  base : Copies W.baseTree.val b.1
  bands : ∀ r ∈ b.2.1, ∃ j, ForestAt L T h code j r
  cover : ∀ i ∈ B.sites, ∃ r ∈ b.2.1, ForestAt L T h code (L.site i).level r
  items : ∃ r, (∀ j, Initial W code (B.keep j) (r j)) ∧
    b.2.2.1 = (descending B.sitesᶜ.card B.sitesᶜ.card).map r
  anchors : ∃ w, Wiring B full code w b.2.2.2 ∧ N.AnchorsAt default (fun j => (w j).1)

variable (wide : ∀ A, N.prior A = fun j _ => T ∩ L.lowPrefix (d.s (j+1)))
    (constant : ∀ A C, N.side A = N.side C)
    (ok : N.BoardSpec code D)

include wide constant ok in
theorem agenda_valid (s : History) :
    N.InputAt (Paper.Cable.read B.sites.card s) (agenda D s) := by
  let v := Paper.Cable.read B.sites.card s
  let active := D.2.2.2.filter (Paper.Cable.Board.enabled s)
  obtain ⟨w,wire,anchors⟩ := ok.anchors
  have graph (r : Strip) (j : ℤ) (f : ForestAt L T h code j r) :
      Presents L T (B.active v) (B.ext full) h (N.prior (B.active v)) j (band active r) := by
    rw [wide]
    exact ⟨wire.strip s j r f.level f.top,f.vertices,f.top,f.base⟩
  refine ⟨ok.base,?_,?_,?_,?_⟩
  · intro b hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    obtain ⟨j,f⟩ := ok.bands r hr
    exact ⟨j,graph r j f⟩
  · intro i hi
    obtain ⟨r,hr,f⟩ := ok.cover i (B.active_sub v hi)
    exact ⟨band active r,List.mem_map.mpr ⟨r,hr,rfl⟩,graph r _ f⟩
  · obtain ⟨r,items,list⟩ := ok.items
    refine ⟨fun j => issue active (r j),?_,?_⟩
    · intro j
      have item := items j
      refine ⟨item.principal,item.mate,item.primary,?_⟩
      intro secondary
      obtain ⟨rank,level,scene,pre⟩ := item.secondary secondary
      have ctx : Market.Context L (B.keep j) (query active (r j)) :=
        ⟨scene.size,scene.costs,scene.masses,scene.top,scene.left,scene.right,scene.rest⟩
      exact Market.district_spec ctx (B.valid full N.apart v) (wire.prefix s rank level pre)
    simp only [agenda,list,List.map_map,Function.comp_def,active]
  · have same : N.AnchorsAt v (fun j => (w j).1) := by
      refine ⟨anchors.number,anchors.pair,anchors.rightLink,anchors.leftLink,anchors.second,
        anchors.alternate,anchors.left,anchors.right,?_⟩
      intro j
      rw [constant (B.active v) (B.active default)]
      exact anchors.side j
    exact ⟨_,same,by simp only [agenda,wire.all,List.map_map,Function.comp_def]⟩

include wide constant ok in
theorem static_batch (hc : IsMetric c) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (fee : ∀ J ⊆ B.sites, ∀ i ∈ B.sites, ∀ U : L.Anchor i (L.U i) (anchorMass L i),
      ∀ Y : L.Anchor i (L.V i) (anchorMass L i),
      pay i ≤ 2.68 * (L.adjustedUnit i * (h - (Orient.loss L (N.side J) i +
        L.contactPremium i (L.U i) U.A + L.contactPremium i (L.V i) Y.A)))) :
    let ans := Paper.Cable.Board.run D
    let v := Paper.Cable.read B.sites.card ans.1
    let kit := ((N.play hT).certified v)
    ans.1.length = B.sites.card ∧ Copies (copies univ kit.kept) ans.2 ∧
    kit.orders.decisions kit.kept ∧ TourAt c (N.replayPrice hT v) ∧
      N.replayPrice hT v ≤ priceCap W (∑ i ∈ B.sites, pay i) := by
  have count : D.2.2.2.length = B.sites.card := by
    obtain ⟨w,wire,_⟩ := ok.anchors
    rw [wire.all,List.length_map,List.length_finRange]
  exact N.dispatched hT hc hn unit (fun x : Paper.Cable.Board.Board => x.2.2.2.length)
    (fun q => agenda q.1 q.2) D count (fun t _ => N.agenda_valid wide constant ok t) fee

end Reservations.Assembly.Discount.Cutoff.Batch.Network
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.Network.static_batch
#print axioms Reservations.Paper.Cable.Board.run_poly
