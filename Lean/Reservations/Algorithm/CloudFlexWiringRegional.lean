import CloudFlexWiringMenu
import CloudFlexWalkRecords
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Recovery of the regional graphs and reverse-deletion lists -/
namespace Reservations.Paper.Attach
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Grid Bands Laminar Assembly
open MetricTSP SmallCut Flex Flex.Measure
set_option maxHeartbeats 1700000
set_option maxRecDepth 8600

abbrev BlockRow := Cluster × Sides

def allContacts (v : Rate) (K : Cells) := (K.product K).filter (Measure.adjacent v)
def removedPair (p : Location) : Delete := (p.2.1,[p.1.1,p.1.2])
def regionData (v : Vectors) (P : List Location) (b : BlockRow) : Backbone :=
  let K := b.1.2.2
  ((K,allContacts (v,b.1.1) K),b.2,(Measure.records v.1 K P).map removedPair)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {R : D.Region} {cs xs : List ℚ} {K : Cells} {s : ℚ}
  {G : List Evaluation} {b : BlockRow}

theorem allContacts_spec (h : Context R cs xs s) (hk : reads (n+1) K = R.children) :
    ListsEdges R R.fullEdges (allContacts ((n+1,cs,xs),s) K) := by
  intro i j
  rw [R.mem_fullEdges]
  constructor
  · rintro ⟨a,ha,hu,hv⟩
    have e := (h.adjacent_iff a).mp (List.mem_filter.mp ha).2
    rwa [hu,hv] at e
  intro e
  have nodes (k : Fin R.children.card) : R.childAt k ∈ reads (n+1) K := by
    rw [hk]
    exact R.kid_mem k
  obtain ⟨U,hU,hu⟩ := reads_iff.mp (nodes i)
  obtain ⟨V,hV,hv⟩ := reads_iff.mp (nodes j)
  refine ⟨(U,V),List.mem_filter.mpr ⟨List.mem_product.mpr ⟨hU,hV⟩,
    (h.adjacent_iff _).mpr ?_⟩,hu,hv⟩
  simpa only [hu,hv] using e

theorem removedPair_spec {p : Location} {t : Region.Step (n+1)}
    (h : AtStep t p) : DeleteFor t (removedPair p) := by
  refine ⟨h.rest,?_⟩
  simp [removedPair,h.first,h.second,Region.Step.ends]

structure BlockRowFor (F : Grid.Blocks L) (R : D.Region) (b : BlockRow) : Prop where
  names : ClusterFor R b.1
  base : ListsEdges R ((L.localPlan R).liftEdges (F R).all) b.2

theorem BlockRowFor.regional {F : Grid.Blocks L} (h : BlockRowFor F R b)
    (hc : edgeVec (n+1) cs = c) (hx' : edgeVec (n+1) xs = x)
    (hg : Summaries L G) :
    Layout F R (regionData (n+1,cs,xs) (locations G) b) := by
  have hp := hg.records (K:=b.1.2.2) (R:=R) h.names.child
  refine ⟨h.names.child,allContacts_spec ⟨hc,hx',h.names.price⟩ h.names.child,h.base,?_,?_⟩
  · intro a ha
    obtain ⟨p,hm,rfl⟩ := List.mem_map.mp ha
    obtain ⟨t,ht,hp⟩ := hp.sound _ hm
    exact ⟨t,ht,removedPair_spec hp⟩
  intro t ht
  obtain ⟨p,hm,hp⟩ := hp.complete t ht
  exact ⟨_,List.mem_map.mpr ⟨p,hm,rfl⟩,removedPair_spec hp⟩

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.BlockRowFor.regional
