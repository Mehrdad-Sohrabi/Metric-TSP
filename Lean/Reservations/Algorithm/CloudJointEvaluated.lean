import CloudJointCommands
import CloudJointFaces
import CloudJointDispatchTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Pricing the returned parity vector and selected ordinary labels

The input at each query contains the current band data, the original
principal rows, rational quotient surveys for the secondary rows, and
the two anchor options at each connector. It contains no selected
secondary purchases, omissions or parity decisions. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch.Network
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Paper.Cable

set_option maxHeartbeats 1000000
set_option maxRecDepth 8700
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full} {h : ℝ}
  {pay : Fin L.m → ℝ} (N : B.Network full h) (hT : Bands.Greedy L.priorityKey T)
  {a : Fin B.sites.card → Action} {D : Dispatch} {s : History}

structure InputAt (a : Fin B.sites.card → Action) (D : Dispatch) : Prop where
  base : Copies W.baseTree.val D.1
  bands : ∀ b ∈ D.2.1, ∃ j, Presents L T (B.active a) (B.ext full) h
    (N.prior (B.active a)) j b
  cover : ∀ i ∈ B.active a, ∃ b ∈ D.2.1, Presents L T (B.active a) (B.ext full) h
    (N.prior (B.active a)) (L.site i).level b
  commands : ∃ r, (∀ j, CommandFor W (B.active a) (B.ext full) (B.keep j) (r j)) ∧
    D.2.2.1 = (descending B.sitesᶜ.card B.sitesᶜ.card).map r
  anchors : ∃ p, N.AnchorsAt a p ∧ D.2.2.2 = (List.finRange B.sites.card).map p

theorem fill_spec (ok : N.InputAt (Paper.Cable.read B.sites.card s) D) :
    N.SheetAt hT (Paper.Cable.read B.sites.card s) (fill D s) := by
  refine ⟨ok.base,ok.bands,ok.cover,?_,?_⟩
  · obtain ⟨r,spec,list⟩ := ok.commands
    have test (j) := command_spec (spec j)
    exact ⟨fun j => command (r j),⟨fun j => (test j).1,fun j => (test j).2.1,
      fun j => (test j).2.2.1,fun j => (test j).2.2.2⟩,
      by simp only [fill,list,List.map_map,Function.comp_def]⟩
  obtain ⟨p,spec,list⟩ := ok.anchors
  exact ⟨_,N.oriented_faces hT spec,by simp only [fill,list,List.map_map,Function.comp_def]⟩

theorem dispatched {α : Type}
    (hc : IsMetric c) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (count : α → ℕ) (input : α × History → Dispatch) (z : α)
    (size : count z = B.sites.card)
    (inputs : ∀ s : History, s.length ≤ B.sites.card →
      N.InputAt (Paper.Cable.read B.sites.card s) (input (z,s)))
    (fee : ∀ J ⊆ B.sites, ∀ i ∈ B.sites, ∀ U : L.Anchor i (L.U i) (anchorMass L i),
      ∀ Y : L.Anchor i (L.V i) (anchorMass L i),
      pay i ≤ 2.68 * (L.adjustedUnit i * (h - (Orient.loss L (N.side J) i +
        L.contactPremium i (L.U i) U.A + L.contactPremium i (L.V i) Y.A)))) :
    let ans := runDispatch count input z
    let v := Paper.Cable.read B.sites.card ans.1
    let kit := ((N.play hT).certified v)
    ans.1.length = B.sites.card ∧ Copies (copies univ kit.kept) ans.2 ∧
    kit.orders.decisions kit.kept ∧ TourAt c (N.replayPrice hT v) ∧
      N.replayPrice hT v ≤ priceCap W (∑ i ∈ B.sites, pay i) :=
  N.evaluated hT hc hn unit count (fun q => fill (input q) q.2) z size
    (fun t le => N.fill_spec hT (inputs t le)) fee

end Reservations.Assembly.Discount.Cutoff.Batch.Network
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.Network.dispatched
#print axioms Reservations.Paper.Cable.runDispatch_poly
