import CloudKeepIdentify
import CloudKeepGenerate
import Reservations.ChildPathLedger
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Recover each local computation from a history row. The first endpoint
determines the parent uniquely, and the final children are exactly the
children absent from the global removal list. -/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP Grid Bands SmallCut MetricTSP
set_option maxHeartbeats 950000
set_option maxRecDepth 7500

abbrev Logged := ℚ × Cells × Arc × Cells
abbrev Archive := Vectors × Cells × List Cluster

def omitListed (n : ℕ) (K : Cells) (U : Cell) := !(listedIn n K U)

def recoverParent (n : ℕ) (B : List Cluster) (U : Cell) :=
  (B.filter (identifies n U)).headD (0,[],[])

def readEvent (z : Archive) (a : Logged) : Evaluation :=
  let n := z.1.1
  let b := recoverParent n z.2.2 a.2.2.1.1
  let rest := a.2.1.filter (omitListed n [a.2.2.1.1,a.2.2.1.2])
  let final := b.2.2.filter (omitListed n z.2.1)
  ((z.1,b.1),(a.2.2.1,rest,a.2.2.2),b.2.2,final)

def recover (z : Archive) (A : List Logged) := A.map (readEvent z)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {cs xs : List ℚ}
    {R : d.Region} {B : List Cluster} {K : Cells} {a : Logged} {A : List Logged}

def extract (n : ℕ) (a : Logged) : Region.Step n :=
  ⟨(a.2.1.map (members n)).toFinset,members n a.2.2.1.1,members n a.2.2.1.2,
    (a.2.2.2.map (members n)).toFinset⟩

theorem recoverParent_spec (hb : Clusters d B) {U : Cell} (hu : members (n+1) U ∈ R.children) :
    ClusterFor R (recoverParent (n+1) B U) := by
  obtain ⟨b,hm,ha⟩ := hb.complete R
  have hy : b ∈ B.filter (identifies (n+1) U) :=
    List.mem_filter.mpr ⟨hm,(ha.identifies_iff _).mpr hu⟩
  unfold recoverParent
  cases eq : B.filter (identifies (n+1) U) with
  | nil => simp [eq] at hy
  | cons y ys =>
    have hy' : y ∈ B.filter (identifies (n+1) U) := by simp [eq]
    obtain ⟨hm',hc⟩ := List.mem_filter.mp hy'
    obtain ⟨Q,hQ⟩ := hb.sound y hm'
    rw [← child_unique ((hQ.identifies_iff _).mp hc) hu]
    exact hQ

theorem omitListed_spec (m : ℕ) (S K : Cells) (U : Piece m) :
    U ∈ ((S.filter (omitListed m K)).map (members m)).toFinset ↔
      U ∈ (S.map (members m)).toFinset ∧ ¬∃ D ∈ K, members m D = U := by
  simp only [List.mem_toFinset,List.mem_map,List.mem_filter,omitListed,
    Bool.not_eq_true',← Bool.not_eq_true,listedIn_iff]
  constructor
  · rintro ⟨D,⟨h,k⟩,rfl⟩
    exact ⟨⟨D,h,rfl⟩,k⟩
  · rintro ⟨⟨D,h,rfl⟩,k⟩
    exact ⟨D,⟨h,k⟩,rfl⟩

theorem readEvent_spec (hb : Clusters d B) (hc : edgeVec (n+1) cs = c)
    (hs : edgeVec (n+1) xs = x)
    (hk : ∀ U, (∃ D ∈ K, members (n+1) D = U) ↔ U ∈ L.removals)
    (ha : extract (n+1) a = L.step i) :
    Snapshot L i (readEvent ((n+1,cs,xs),K,B) a) := by
  have hu : members (n+1) a.2.2.1.1 ∈ (L.site i).children := by
    have h := L.removal_parent i (show (L.step i).U ∈ (L.step i).ends from mem_insert_self _ _)
    rw [← ha] at h
    exact h
  have hp := recoverParent_spec hb hu
  refine ⟨rfl,⟨hc,hs,hp.price⟩,?_,hp.child,?_⟩
  · rw [← ha]
    refine ⟨rfl,rfl,?_,rfl⟩
    ext U
    dsimp only [readEvent]
    rw [omitListed_spec]
    simp only [Region.Step.rest,extract,mem_erase,List.mem_cons,List.not_mem_nil,or_false,
      exists_eq_or_imp,exists_eq_left,not_or,ne_eq]
    tauto
  · ext U
    dsimp only [readEvent]
    rw [omitListed_spec,hk,hp.child]
    constructor
    · exact fun h => Classical.byContradiction fun z => h.2 (L.removed_of_not_final h.1 z)
    · exact fun h => ⟨(L.localPlan _).final_sub h,L.final_not_removed h⟩

theorem recover_spec (hb : Clusters d B) (hc : edgeVec (n+1) cs = c)
    (hs : edgeVec (n+1) xs = x)
    (hk : ∀ U, (∃ D ∈ K, members (n+1) D = U) ↔ U ∈ L.removals)
    (hsound : ∀ a ∈ A, ∃ i, extract (n+1) a = L.step i)
    (hall : ∀ i, ∃ a ∈ A, extract (n+1) a = L.step i) :
    Summaries L (recover ((n+1,cs,xs),K,B) A) := by
  constructor
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    obtain ⟨j,hj⟩ := hsound a ha
    exact ⟨j,readEvent_spec hb hc hs hk hj⟩
  · intro j
    obtain ⟨a,ha,hj⟩ := hall j
    exact ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,readEvent_spec hb hc hs hk hj⟩

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.recover_spec
