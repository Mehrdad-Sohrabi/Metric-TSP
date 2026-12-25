import CloudFlexMarkScan
import CloudJointGather
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Recovering each minimal connector from the original tree

A costly edge belongs to the connector precisely when removing it
from the tree separates the two anchors. This avoids selecting a
path by an auxiliary minimization argument in the machine.
-/
noncomputable section
namespace Reservations.Paper.Cable.Fresh
open MetricTSP TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly.Discount.Cutoff Marker Marker.Lifted
open Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Flex Route Bypass Matching
open SimpleGraph hiding support
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

variable {n : ℕ} {E D T : Labels (n+1)} {u v : Fin (n+1)} {e : Label (n+1)}

theorem support_eq (F : Labels (n+1)) : support F.val = edgeGraph F := by
  ext a b
  simp [edgeGraph_adj,support,SimpleGraph.fromEdgeSet_adj]

theorem path_iff (tree : IsSpanningTree (n+1) T)
    (p : Minimal E D u v) (ss : E ⊆ T) (sub : D ⊆ T) (dis : Disjoint E D) :
    e ∈ D ↔ e ∈ T ∧ e ∉ E ∧ ¬(edgeGraph (T.erase e)).Reachable u v := by
  constructor
  · intro he
    have off : e ∉ E := fun h => disjoint_left.mp dis h he
    refine ⟨sub he,off,?_⟩
    intro trail
    let G := E ∪ D.erase e
    have path : (support (insert e G).val).Reachable u v := by
      rw [show insert e G = E ∪ D by rw [show G = E ∪ D.erase e from rfl,←union_insert,insert_erase he]]
      exact p.path
    obtain ⟨a,ha,b,hb,eq⟩ := inserted path (p.necessary _ he)
    have small : G ⊆ T.erase e := by
      intro f hf
      rcases mem_union.mp hf with m|m
      · exact mem_erase.mpr ⟨fun eq => off (eq ▸ m),ss m⟩
      exact mem_erase.mpr ⟨(mem_erase.mp m).1,sub (mem_erase.mp m).2⟩
    have left := mem_component.mp (Route.sub small _ ha)
    have right := mem_component.mp (Route.sub small _ hb)
    rw [support_eq] at left right
    have reach := left.symm.trans (trail.trans right)
    have inTree : s(a,b) ∈ T := eq ▸ sub he
    have ac := isAcyclic_edgeGraph_of_isSpanningTree tree
    have adj := edgeGraph_adj.mpr ⟨inTree,mt Sym2.mk_isDiag_iff.mpr (tree.1 _ inTree)⟩
    apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ac adj)
    refine reach.mono ?_
    intro x y hxy
    obtain ⟨mem,ne⟩ := edgeGraph_adj.mp hxy
    exact deleteEdges_adj.mpr ⟨edgeGraph_adj.mpr ⟨(mem_erase.mp mem).2,ne⟩,
      fun hit => (mem_erase.mp mem).1 ((Set.mem_singleton_iff.mp hit).trans eq.symm)⟩
  rintro ⟨_,off,no⟩
  by_contra ne
  have trail := p.path
  rw [support_eq] at trail
  apply no
  refine trail.mono (edgeGraph_mono ?_)
  intro f hf
  exact mem_erase.mpr ⟨fun eq => (mem_union.mp (show e ∈ E ∪ D from eq ▸ hf)).elim off ne,
    union_subset ss sub hf⟩

variable {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {W : Realized L T}
  {path : Fin L.m → Labels (n+1)} {S : Finset (Fin L.m)} {h : ℝ}
  (R : Lifted.Portfolio W S h path) {i : Fin L.m}

include R in
theorem original (hi : i ∈ S) : path i ⊆ T := by
  intro e he
  have g : e ∈ W.plan.G := Route.allowed (mem_union_right _ (R.sub _ hi he))
  change e ∈ T.val
  rw [←W.full,Incidence.Plan.full,Multiset.mem_add,Multiset.mem_add]
  exact .inl (.inl g)

theorem member_iff (hT : Bands.Greedy L.priorityKey T) (hi : i ∈ S) :
    e ∈ path i ↔ e ∈ T ∧ e ∉ L.lowPrefix (Route.splitAt L i h) ∧
      ¬(edgeGraph (T.erase e)).Reachable (R.obs i hi).p (R.obs i hi).q := by
  have apart : Disjoint (Route.lifted W i h) (path i) :=
    Disjoint.mono_right (R.sub i hi) (Route.apart_lifted ..)
  rw [path_iff hT.tree (R.min _ hi) inter_subset_left (original R hi) apart,Route.lifted,mem_inter]
  tauto

theorem anchor_iff (hT : Bands.Greedy L.priorityKey T) (hi : i ∈ S)
    (hu : u ∈ (R.obs i hi).X.A) (hv : v ∈ (R.obs i hi).Y.A) :
    e ∈ path i ↔ e ∈ T ∧ e ∉ Route.lifted W i h ∧
      ¬(edgeGraph (T.erase e)).Reachable u v := by
  let f := R.obs i hi
  let E := Route.lifted W i h
  have apart : Disjoint E (path i) := Disjoint.mono_right (R.sub i hi) (Route.apart_lifted ..)
  rw [path_iff hT.tree (R.min _ hi) inter_subset_left (original R hi) apart]
  refine and_congr_right fun _ => and_congr_right fun off => not_congr ?_
  have small : E ⊆ T.erase e := fun _ he =>
    mem_erase.mpr ⟨fun eq => off (eq ▸ he),(mem_inter.mp he).1⟩
  have a : u ∈ component E f.p := by
    rw [show E = Route.lifted W i h from rfl,Route.whole_lifted
      (mem_filter.mp f.X.final).2 W hT f.band f.hp]
    exact part_contains (window _ _ f.band) (mem_filter.mp f.X.final).2 hu
  have b : v ∈ component E f.q := by
    rw [show E = Route.lifted W i h from rfl,Route.whole_lifted
      (mem_filter.mp f.Y.final).2 W hT f.band f.hq]
    exact part_contains (window _ _ f.band) (mem_filter.mp f.Y.final).2 hv
  have l := mem_component.mp (Route.sub small _ a)
  have r := mem_component.mp (Route.sub small _ b)
  rw [support_eq] at l r
  exact ⟨fun p => l.symm.trans (p.trans r),fun p => l.trans (p.trans r.symm)⟩

theorem terminal (hT : Bands.Greedy L.priorityKey T) (hi : i ∈ S)
    (hv : v ∈ (R.obs i hi).Y.A) :
    component (Route.lifted W i h) v = endCell R i hi := by
  let f := R.obs i hi
  rw [endCell,Route.whole_lifted (mem_filter.mp f.Y.final).2 W hT f.band hv,
    Route.whole_lifted (mem_filter.mp f.Y.final).2 W hT f.band f.hq]

end Reservations.Paper.Cable.Fresh
#print axioms Reservations.Paper.Cable.Fresh.member_iff

