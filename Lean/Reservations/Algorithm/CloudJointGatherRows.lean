import CloudJointGather
import CloudJointProbeRead
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Building the input of a complete spine pass

Each station records a cable with its anchor labels, its band strip,
the primary contacts, the contacts of both members and the opposite
anchor. The machine builds both forests and the prefix per station. -/
namespace Reservations.Paper.Cable.PathBoard
open Board

abbrev Station := Wire × Strip × City × City × City
abbrev Stations := List Station
abbrev Roster := Rows × Rows × List Item × Stations

def pathway (tree : Rows) (r : Strip) (c : City) :=
  paths (r.2.1.1.length,tree,r.2.1.2,c)

def corridor (tree : Rows) (w : Station) :=
  pathway tree w.2.1 w.2.2.2.1

def leads (tree : Rows) (all : Stations) (w : Station) :=
  w.2.1.2.2 ++ (all.filter fun z => priorWire w.1 z.1).flatMap (corridor tree)

def survey (tree : Rows) (all : Stations) (w : Station) : Probe :=
  (w.1,w.2.1.2.1.1.length,leads tree all w,pathway tree w.2.1 w.2.2.1,w.2.2.2.2)

def preparePlan (b : Roster) : Plan :=
  (b.2.1,b.2.2.2.map (·.2.1),b.2.2.1,b.2.2.2.map (survey b.1 b.2.2.2))

def runRoster (b : Roster) := PathBoard.run (preparePlan b)

noncomputable section
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Bands.Schedules.Realized Bands.Schedules.Realized.CableOrder
open Assembly.Discount.Cutoff Incidence Incidence.Plan Attachments Attachments.Connectors
open Manuscript.Sparse.Triangle Paths.Graphic Spokes Grid
set_option maxHeartbeats 670000
set_option maxRecDepth 8500

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full}
  {code : ℤ ↪ ℕ} {p : Fin B.sites.card → Station} {ps : Stations}
  {F : Finset (Fin L.m)} {tree : Rows}

structure SurveyInput (B : Batch W) (full : ∀ R, (L.localPlan R).Full) (code : ℤ ↪ ℕ)
    (F : Finset (Fin L.m)) (tree : Rows) (p : Fin B.sites.card → Station) (ps : Stations) : Prop where
  all : ps = (List.finRange B.sites.card).map p
  wire : Wiring B full code (fun j => (p j).1) (ps.map Prod.fst)
  treeRows : Records T tree
  lev : ∀ j, (p j).2.1.1 = code (L.site (B.pick j)).level
  size : ∀ j, (p j).2.1.2.1.1.length = n+1
  top : ∀ j, Records (T ∩ L.lowPrefix (Route.top L (B.pick j))) (p j).2.1.2.1.2
  base : ∀ j, Records (T ∩ L.lowPrefix (ceiling d (L.site (B.pick j)).level 0.025)) (p j).2.1.2.2
  primary : ∀ j, ∀ u : Fin (n+1), u.val ∈ (p j).2.2.1 ↔
    ∃ K ∈ L.finalContactsAt (B.pick j) (primaryEnd L F (B.pick j)), u ∈ K
  both : ∀ j, ∀ u : Fin (n+1), u.val ∈ (p j).2.2.2.1 ↔ ∃ K ∈ contacts L (B.pick j), u ∈ K
  sources : ∀ j, ∀ y : Fin (n+1), y.val ∈ (p j).2.2.2.2 ↔
    ∃ Y : L.Anchor (B.pick j) (otherEnd L F (B.pick j)) (anchorMass L (B.pick j)), y ∈ Y.A
  flag : ∀ j, (p j).1.1.2.2 = true ↔ B.pick j ∈ F

namespace SurveyInput
variable (data : SurveyInput B full code F tree p ps) (hT : Bands.Greedy L.priorityKey T)
include data

theorem before (i j : Fin B.sites.card) :
    priorWire (p i).1 (p j).1 = true ↔
      (L.site (B.pick j)).level = (L.site (B.pick i)).level ∧ B.pick j < B.pick i := by
  rw [priorWire,Bool.and_eq_true,data.wire.level i,data.wire.same j,data.wire.rank j,
    data.wire.rank i,decide_eq_true_eq]
  rfl

include hT

theorem branch (i : Fin B.sites.card) :
    Records (spine L T (B.pick i)) (corridor tree (p i)) := by
  have wf := subset_edgeFinset_of_isSpanningTree hT.tree
  exact paths_spec (t:=((p i).2.1.2.1.1.length,tree,(p i).2.1.2.1.2,(p i).2.2.2.1))
    wf (inter_subset_left.trans wf) (data.size i) data.treeRows (data.top i) (data.both i)

theorem mainPath (i : Fin B.sites.card) :
    Records (primaryPath L T F (B.pick i)) (pathway tree (p i).2.1 (p i).2.2.1) := by
  have wf := subset_edgeFinset_of_isSpanningTree hT.tree
  exact paths_spec (t:=((p i).2.1.2.1.1.length,tree,(p i).2.1.2.1.2,(p i).2.2.1))
    wf (inter_subset_left.trans wf) (data.size i) data.treeRows (data.top i) (data.primary i)

theorem earlier (i : Fin B.sites.card) :
    Records (front L T B.sites (L.site (B.pick i)).level (B.pick i)) (leads tree ps (p i)) := by
  refine (data.base i).append ?_
  intro u v
  constructor
  · intro hit
    obtain ⟨z,hz,edge⟩ := List.mem_flatMap.mp hit
    obtain ⟨hz,before⟩ := List.mem_filter.mp hz
    rw [data.all] at hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    obtain ⟨level,lt⟩ := (data.before i j).mp before
    exact mem_biUnion.mpr ⟨B.pick j,mem_filter.mpr ⟨B.mem j,lt,level⟩,
      (data.branch hT j u v).mp edge⟩
  intro hit
  obtain ⟨k,hk,edge⟩ := mem_biUnion.mp hit
  obtain ⟨mem,lt,level⟩ := mem_filter.mp hk
  rw [←B.image] at mem
  obtain ⟨j,_,rfl⟩ := mem_image.mp mem
  have atSite : p j ∈ ps := by rw [data.all];exact List.mem_map.mpr ⟨j,by simp,rfl⟩
  exact List.mem_flatMap.mpr ⟨p j,List.mem_filter.mpr
    ⟨atSite,(data.before i j).mpr ⟨level,lt⟩⟩,(data.branch hT j u v).mpr edge⟩

theorem surveyed : Surveyed B full code F (fun j => survey tree ps (p j))
    (ps.map (survey tree ps)) := by
  refine ⟨?_,?_,data.size,data.earlier hT,data.mainPath hT,data.sources,data.flag⟩
  · rw [data.all,List.map_map]
    rfl
  have wires : (ps.map (survey tree ps)).map Prod.fst = ps.map Prod.fst := by
    rw [List.map_map]
    rfl
  rw [wires]
  exact data.wire

end SurveyInput
end
end Reservations.Paper.Cable.PathBoard
#print axioms Reservations.Paper.Cable.PathBoard.SurveyInput.surveyed
