import CloudJointProbeRead
import CloudJointFaces
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Assembling the correct ticket and side for each level -/
noncomputable section
namespace Reservations.Paper.Cable.PathBoard
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Bands.Schedules.Realized Bands.Schedules.Realized.CableOrder
open Assembly.Discount.Cutoff Incidence Incidence.Plan Attachments Attachments.Connectors
open Manuscript.Sparse.Triangle Board Paths.Graphic Spokes Grid

set_option maxHeartbeats 860000
set_option maxRecDepth 8200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full}
  {code : ℤ ↪ ℕ} {p : Fin B.sites.card → Probe} {ps : Probes}
  {F : Finset (Fin L.m)} {s : History}

structure LabelsAt (B : Batch W) (full : ∀ R, (L.localPlan R).Full)
    (p : Fin B.sites.card → Probe) : Prop where
  pair : ∀ j, Names (W.plan.a (B.pick j)) (p j).1.1.1.2.1.1
  rightLink : ∀ j, Names (B.rightLink full j) (p j).1.1.1.2.1.2.1
  leftLink : ∀ j, Names (B.leftLink full j) (p j).1.1.2.1
  second : ∀ j, Names (W.plan.b (B.pick j)) (p j).1.1.1.2.1.2.2.1
  alternate : ∀ j, Names (W.plan.alt (B.pick j)) (p j).1.1.1.2.1.2.2.2
  left : ∀ j, Side (L.U (B.pick j)) (p j).1.1.1.2.2.1
  right : ∀ j, Side (L.V (B.pick j)) (p j).1.1.1.2.2.2

namespace Surveyed
variable (ok : Surveyed B full code F p ps) (hT : Bands.Greedy L.priorityKey T)
  (valid : L.CablesValid (B.active (read B.sites.card s)) (B.ext full))
include ok hT valid

theorem strip (t : ℤ) (r : Strip) (key : r.1 = code t) :
    Ledger Fin.val (subsetAt L (B.active (read B.sites.card s)) t) (B.ext full)
      (prereq L T B.sites (B.active (read B.sites.card s)) (B.ext full) F t)
      (panel (liveWires ps s) (liveProbes ps s) r).2.2 := by
  refine ⟨?_,?_,fun _ _ h => h⟩
  · intro q hq
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hit,level⟩ := List.mem_filter.mp hu
    obtain ⟨j,hj,rfl⟩ := ok.mem.mp hit
    rw [key,ok.wire.same] at level
    exact ⟨B.pick j,mem_filter.mpr ⟨mem_image_of_mem B.pick hj,level⟩,
      ok.wire.rank j,ok.wire.arc j,ok.requirement hT valid j level⟩
  intro i hi
  obtain ⟨hit,level⟩ := mem_filter.mp hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hit
  have matchLevel : Board.same r.1 (p j).1 = true := by rw [key,ok.wire.same];exact level
  have yes := ok.mem (s:=s) |>.mpr ⟨j,hj,rfl⟩
  exact ⟨ticket (liveWires ps s) (p j),List.mem_map.mpr
    ⟨p j,List.mem_filter.mpr ⟨yes,matchLevel⟩,rfl⟩,ok.wire.rank j,ok.wire.arc j,
    ok.requirement hT valid j level⟩

theorem faces {h : ℝ} (N : B.Network full h)
    (labels : LabelsAt B full p)
    (side : ∀ A, N.side A = univ.filter fun i =>
      if revertSide L T B.sites A (B.ext full) F i then i ∉ F else i ∈ F) :
    N.AnchorsAt (read B.sites.card s) (fun j => choice (liveWires ps s) (p j)) := by
  refine ⟨ok.wire.number,labels.pair,labels.rightLink,labels.leftLink,labels.second,
    labels.alternate,labels.left,labels.right,?_⟩
  intro j
  simp only [choice,side,mem_filter,mem_univ,true_and]
  rw [if_congr (ok.flips hT valid j) rfl rfl]
  split
  · rw [Bool.not_eq_true',←Bool.not_eq_true,ok.flag]
  exact ok.flag j

end Surveyed
end Reservations.Paper.Cable.PathBoard
#print axioms Reservations.Paper.Cable.PathBoard.Surveyed.strip
#print axioms Reservations.Paper.Cable.PathBoard.Surveyed.faces
