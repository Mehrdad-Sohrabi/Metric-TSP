import CloudFlexBOutput
import CloudFlexZConstruct
import CloudWallProfileData
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Recovering all optimized regional forests from the shift history

The raw procedure computes its own forest by a deterministic scan
in each region. The certificate chooses the corresponding family of
block restrictions and shows that every pricing search with the same
inside links admits these optimized forests.
-/

namespace Reservations.Paper.Basis
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Attach Flex
open SmallCut Flex.Measure Laminar Bands MetricTSP Assembly
set_option maxHeartbeats 2300000
set_option maxRecDepth 9400

abbrev Journal := Archive × List Logged
abbrev Environment := (Vectors × Cells) × List Location

def history (z : Environment) (b : Cluster) : History :=
  let n := z.1.1.1
  let F := b.2.2.filter (omitListed n z.1.2)
  (((z.1.1,b.1),F),Measure.records n b.2.2 z.2)

def populate (z : Environment) (b : Cluster) : BlockRow := (b, solve (history z b))

def optimize (j : Journal) : Materials :=
  let g := recover j.1 j.2
  let b := Proposals.Site.uniqueRecords j.1.1.1 j.1.2.2
  (j.1.1,b.map (populate ((j.1.1,j.1.2.1),locations g)),g)

def wire (j : Journal) := construct (optimize j)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {R : D.Region} {cs xs : List ℚ} {K : Cells} {b : Cluster}
  {G : List Evaluation} {B : List Cluster} {A : List Logged}

theorem populate_spec (hs : Summaries L G) (hc : edgeVec (n+1) cs = c)
    (hx' : edgeVec (n+1) xs = x) (hb : ClusterFor R b)
    (hk : ∀ U, (∃ D ∈ K, members (n+1) D = U) ↔ U ∈ L.removals) :
    ∃ T : (L.localPlan R).BlockTrees, Optimal (L.localPlan R) T ∧
      ListsEdges R ((L.localPlan R).liftEdges T.all)
        (populate (((n+1,cs,xs),K),locations G) b).2 := by
  have hf : reads (n+1) (b.2.2.filter (omitListed (n+1) K)) = (L.localPlan R).final := by
    ext U
    rw [reads,omitListed_spec,hk,hb.child]
    constructor
    · exact fun h => Classical.byContradiction fun z => h.2 (L.removed_of_not_final h.1 z)
    exact fun h => ⟨(L.localPlan _).final_sub h,L.final_not_removed h⟩
  exact solve_spec hx (cs:=cs) (xs:=xs) (s:=b.1) ⟨hc,hx',hb.price⟩ hf (hs.records hb.child)

theorem optimize_spec (hb : Clusters D B) (hc : edgeVec (n+1) cs = c)
    (hx' : edgeVec (n+1) xs = x)
    (hk : ∀ U, (∃ D ∈ K, members (n+1) D = U) ↔ U ∈ L.removals)
    (hsound : ∀ a ∈ A, ∃ i, extract (n+1) a = L.step i)
    (hall : ∀ i, ∃ a ∈ A, extract (n+1) a = L.step i) :
    ∃ (F : Grid.Blocks L) (I : List D.Region) (T : D.Region → BlockRow)
      (G : List Evaluation), (∀ R, Optimal (L.localPlan R) (F R)) ∧
      I.Nodup ∧ I.toFinset = univ ∧ (∀ R, BlockRowFor F R (T R)) ∧ Summaries L G ∧
      optimize (((n+1,cs,xs),K,B),A) = ((n+1,cs,xs),I.map T,G) := by
  have hs := recover_spec hb hc hx' hk hsound hall
  obtain ⟨I,f,nd,all,eq,ok⟩ := Proposals.Site.uniqueRecords_spec hb
  let g := recover ((n+1,cs,xs),K,B) A
  let z : Environment := (((n+1,cs,xs),K),locations g)
  choose F paid rows using (fun R : D.Region => populate_spec hs hc hx' (ok R) hk)
  refine ⟨F,I,populate z ∘ f,g,paid,nd,?_,fun R => ⟨ok R,rows R⟩,hs,?_⟩
  · exact eq_univ_of_forall (fun R => List.mem_toFinset.mpr (all R))
  simp only [optimize,eq,List.map_map,z,g]

end
end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.optimize_spec

