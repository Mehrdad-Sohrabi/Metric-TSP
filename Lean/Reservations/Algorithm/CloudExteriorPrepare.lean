import CloudExteriorEligible
import CloudExteriorSingle
import CloudWallProfileData
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The input to the single-exit scorer can be produced from the
same shifted clusters and removal records used to price walls.
Nonparents carry zero price and an empty candidate list. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Paper.Flex Paper.Flex.Measure Paper.SmallCut
  Paper.Proposals.Site RecursiveTSP Bands
open MetricTSP (edgeVec)
open scoped Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 8000

def buildLine (v : Vectors) (K : Cells) (B : List Cluster) (U : Cell) : Line :=
  let r := recordAt v.1 B U
  (r.1,U,distinctCells v.1 (Code.tested (v,r.1) K U r.2.2))

def buildLines (v : Vectors) (K : Cells) (B : List Cluster) :=
  (distinctCells v.1 (allNodes v.1 B)).map (buildLine v K B)

def prepare (n : ℕ) (xs costs : List ℚ) (K : Cells) (B : List Cluster) : Single :=
  ((n,xs),costs,buildLines (n+1,costs,xs) K B)

theorem distinct_nodup (m : ℕ) (W : Cells) :
    ((distinctCells m W).map (members m)).Nodup :=
  (distinct_spec m W [] (by simp)).1

theorem distinct_eq (m : ℕ) (W : Cells) :
    reads m (distinctCells m W) = reads m W := by
  ext P
  simp only [reads,List.mem_toFinset,distinctCells,(distinct_spec m W [] (by simp)).2 P,
    List.map_nil,List.not_mem_nil,or_false]

variable {n : ℕ} {xs costs : List ℚ} {K : Cells} {B : List Cluster}
    {hx : edgeVec (n+1) xs ∈ subtourLP (n+1)}
    {d : Bands (edgeVec (n+1) costs) (edgeVec (n+1) xs)}
    {H : d.Schedules hx}
    (hb : Clusters d B)
    (hr : ∀ U, (∃ D ∈ K, members (n+1) D = U) ↔ U ∈ H.removals)
local notation "M" => members (n+1)
local notation "vs" => (n+1,costs,xs)
include hb

theorem node_set : reads (n+1) (distinctCells (n+1) (allNodes (n+1) B)) = d.nodes := by
  rw [distinct_eq]
  ext P
  rw [reads_iff,node_iff hb]

theorem no_cluster (P : Cell) (miss : ¬∃ R : d.Region, R.P = M P) :
    recordAt (n+1) B P = (0,[],[]) := by
  have eq : (B.filter fun r => equalCity (n+1) P r.2.1) = [] := by
    refine List.filter_eq_nil_iff.mpr fun r hr h => ?_
    obtain ⟨R,hR⟩ := hb.sound r hr
    exact miss ⟨R,hR.parent.symm.trans ((equalCity_iff ..).mp h).symm⟩
  rw [recordAt,eq]
  rfl

include hr in
theorem buildLine_ok (P : Cell) (hp : M P ∈ d.nodes) :
    let r := buildLine vs K B P
    RowData H.regionList r.2.1 r.2.2 r.1 Column.rho := by
  dsimp only [buildLine]
  let r := recordAt (n+1) B P
  have main : (r.1:ℝ) = H.regionList.price (M P) ∧
      reads (n+1) (Code.tested (vs,r.1) K P r.2.2) = H.tested (M P) := by
    by_cases parent : ∃ R : d.Region, R.P = M P
    · obtain ⟨R,hR⟩ := parent
      have ok := recordAt_spec hb hR.symm
      refine ⟨ok.price.trans ?_,Code.tested_eq (R:=R) ⟨rfl,rfl,ok.price⟩ hR.symm ok.child hr⟩
      rw [← hR,H.region_price]
    have empty : H.tested (M P) = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun U hu =>
        parent ⟨_,(H.tested_some hu).choose_spec.1⟩
    rw [show r = _ from no_cluster hb P parent,empty]
    change ((0:ℚ):ℝ) = d.atNode Region.price (M P) ∧ _
    simp [atNode,parent,Code.tested,reads]
  exact ⟨hp,main.1,rfl,distinct_nodup _ _,(distinct_eq _ _).trans main.2⟩

include hr in
theorem prepared : Prepared H (buildLines vs K B) := by
  have eq : names (buildLines vs K B) = distinctCells (n+1) (allNodes (n+1) B) := by
    simp only [names,buildLines,List.map_map,Function.comp_def,buildLine]
    exact List.map_id (l:=distinctCells (n+1) (allNodes (n+1) B))
  constructor
  · rw [eq]
    exact node_set hb
  · rw [eq]
    exact distinct_nodup _ _
  intro z hz
  obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hz
  apply buildLine_ok hb hr
  rw [←node_set hb]
  exact reads_iff.mpr ⟨_,hP,rfl⟩

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.prepared
