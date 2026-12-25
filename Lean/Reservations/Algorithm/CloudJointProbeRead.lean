import CloudJointProbeSearch
import CloudJointWire
import Reservations.CloudJointSpinePay
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Reading the graph of earlier cables and testing the path -/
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

structure Surveyed (B : Batch W) (full : ∀ R, (L.localPlan R).Full) (code : ℤ ↪ ℕ)
    (F : Finset (Fin L.m)) (p : Fin B.sites.card → Probe) (ps : Probes) : Prop where
  all : ps = (List.finRange B.sites.card).map p
  wire : Wiring B full code (fun j => (p j).1) (ps.map Prod.fst)
  size : ∀ j, (p j).2.1 = n+1
  forest : ∀ j, Records (front L T B.sites (L.site (B.pick j)).level (B.pick j)) (p j).2.2.1
  path : ∀ j, Records (primaryPath L T F (B.pick j)) (p j).2.2.2.1
  sources : ∀ j, ∀ y : Fin (n+1), y.val ∈ (p j).2.2.2.2 ↔
    ∃ Y : L.Anchor (B.pick j) (otherEnd L F (B.pick j)) (anchorMass L (B.pick j)), y ∈ Y.A
  flag : ∀ j, (p j).1.1.2.2 = true ↔ B.pick j ∈ F

def liveWires (ps : Probes) (s : History) := (ps.map Prod.fst).filter (Board.enabled s)
def liveProbes (ps : Probes) (s : History) := ps.filter (fun p => Board.enabled s p.1)

namespace Surveyed
variable (ok : Surveyed B full code F p ps)
include ok

theorem mem {u : Probe} :
    u ∈ liveProbes ps s ↔ ∃ j ∈ activeOf (read B.sites.card s), p j = u := by
  rw [liveProbes,ok.all,List.mem_filter,List.mem_map]
  constructor
  · rintro ⟨⟨j,_,rfl⟩,good⟩
    exact ⟨j,(ok.wire.active_mem s j).mp good,rfl⟩
  rintro ⟨j,hj,rfl⟩
  exact ⟨⟨j,by simp,rfl⟩,(ok.wire.active_mem s j).mpr hj⟩

theorem prior (i j : Fin B.sites.card) :
    priorWire (p i).1 (p j).1 = true ↔
      (L.site (B.pick j)).level = (L.site (B.pick i)).level ∧ B.pick j < B.pick i := by
  rw [priorWire,Bool.and_eq_true,ok.wire.level i,ok.wire.same,ok.wire.rank j,
    ok.wire.rank i,decide_eq_true_eq]
  rfl

theorem graph (s : History) (i : Fin B.sites.card) :
    Records (board L T B.sites (B.active (read B.sites.card s)) (B.ext full) (B.pick i))
      (beforeLinks (liveWires ps s) (p i)) := by
  refine (ok.forest i).append ?_
  intro u v
  constructor
  · intro present
    obtain ⟨z,hz,edge⟩ := List.mem_flatMap.mp present
    obtain ⟨hit,active⟩ := List.mem_filter.mp hz
    obtain ⟨j,hj,rfl⟩ := ok.wire.mem.mp hit
    obtain ⟨sameLevel,before⟩ := (ok.prior i j).mp active
    exact mem_image.mpr ⟨B.pick j,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_image_of_mem B.pick hj,before⟩,sameLevel⟩,
      (mem_singleton.mp ((ok.wire.arc j u v).mp edge)).symm⟩
  intro present
  obtain ⟨k,hk,edge⟩ := mem_image.mp present
  obtain ⟨hk,sameLevel⟩ := mem_filter.mp hk
  obtain ⟨hit,before⟩ := mem_filter.mp hk
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hit
  exact List.mem_flatMap.mpr ⟨(p j).1,List.mem_filter.mpr
    ⟨ok.wire.mem.mpr ⟨j,hj,rfl⟩,(ok.prior i j).mpr ⟨sameLevel,before⟩⟩,
    (ok.wire.arc j u v).mpr (mem_singleton.mpr edge.symm)⟩

variable (hT : Bands.Greedy L.priorityKey T)
  (valid : L.CablesValid (B.active (read B.sites.card s)) (B.ext full))
include hT valid

theorem flips (i : Fin B.sites.card) :
    test (liveWires ps s) (p i) = true ↔
      revertSide L T B.sites (B.active (read B.sites.card s)) (B.ext full) F (B.pick i) := by
  have sub : L.CablesValid ((B.active (read B.sites.card s)).filter (· < B.pick i))
      (B.ext full) := fun k h => valid k (mem_filter.mp h).1
  have wf : board L T B.sites (B.active (read B.sites.card s)) (B.ext full) (B.pick i)
      ⊆ TSPGap.edgeFinset (n+1) := union_subset (front_hi.trans
        (inter_subset_left.trans (subset_edgeFinset_of_isSpanningTree hT.tree))) (sub.subset _)
  rw [test_spec (ok.size i) wf (ok.graph s i) (ok.path i)]
  constructor
  · rintro ⟨y,hy,hit⟩
    obtain ⟨Y,member⟩ := (ok.sources i y).mp hy
    exact ⟨Y,y,member,hit⟩
  rintro ⟨Y,y,member,hit⟩
  exact ⟨y,(ok.sources i y).mpr ⟨Y,member⟩,hit⟩

theorem requirement (i : Fin B.sites.card) {j : ℤ} (level : (L.site (B.pick i)).level = j) :
    Records (prereq L T B.sites (B.active (read B.sites.card s)) (B.ext full) F j (B.pick i))
      (need (liveWires ps s) (p i)) := by
  subst j
  rw [need,prereq,if_congr (ok.flips hT valid i) rfl rfl]
  by_cases rev : revertSide L T B.sites (B.active (read B.sites.card s)) (B.ext full) F (B.pick i)
  · rw [ite_eq_right (fun h => h.2.2 rev),ite_eq_left rev]
    exact ok.forest i
  rw [ite_eq_left ⟨B.mem i,rfl,rev⟩,ite_eq_right rev]
  exact (ok.forest i).append (ok.path i)

end Surveyed
end Reservations.Paper.Cable.PathBoard
#print axioms Reservations.Paper.Cable.PathBoard.Surveyed.requirement
