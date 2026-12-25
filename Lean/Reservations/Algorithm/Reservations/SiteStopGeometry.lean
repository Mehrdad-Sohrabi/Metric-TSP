import Reservations.SiteStopCut
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Stopping a removed member with the principal-component test (§12)
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule Bands.Residual Twins Exposure
set_option maxHeartbeats 2500000
set_option maxRecDepth 6100
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
  {L : D.Schedules hx} {C : ChildTrees D}

def geometricStop (L : D.Schedules hx) (U : Piece n) :=
  ∃ i, U ∈ (L.step i).ends ∧ cutSum x U - pairSum x U ((L.step i).C.biUnion id) ≤ 1

theorem tested_stops (L : D.Schedules hx) (i : Fin L.m) :
    geometricStop L (L.step i).U := by
  have hz : 0 ≤ ((L.step i).trial x).z := by
    apply Incidence.paperPolicy.nonneg.trans
    have h := (L.selected i).eligible.2.2
    refine le_trans ?_ h
    rw [Incidence.Policy.threshold]
    split_ifs
    · exact le_rfl
    · exact Incidence.paperPolicy.ordered
    exact Incidence.paperPolicy.ordered.trans Incidence.paperPolicy.ordered'
  have hb : ((L.step i).trial x).b = cutSum x (L.step i).U -
      pairSum x (L.step i).U (L.step i).V -
        pairSum x (L.step i).U ((L.step i).C.biUnion id) := rfl
  have ht : ((L.step i).trial x).x = pairSum x (L.step i).U (L.step i).V := rfl
  rw [Incidence.Trial.z,hb,ht] at hz
  exact ⟨i,mem_insert_self ..,by linarith only [hz]⟩

theorem both_stop (L : D.Schedules hx) (i : Fin L.m)
    (hd : mateDifference x (L.step i) ≤ (L.trial i).z) {U : Piece n}
    (hu : U ∈ (L.step i).ends) : geometricStop L U := by
  rcases mem_insert.mp hu with h|h
  · rw [h]
    exact tested_stops L i
  rw [mem_singleton.mp h]
  refine ⟨i,mem_insert_of_mem (mem_singleton_self _),?_⟩
  change mateDifference x (L.step i) ≤ 1-pairSum x (L.step i).U (L.step i).V-
    ((L.step i).trial x).b at hd
  rw [mateDifference] at hd
  linarith only [hd]

theorem stop_floor (rev : ReverseCover L C) (i : Fin L.m) {U : Piece n}
    (hu : U ∈ (L.step i).ends) (hs : geometricStop L U)
    {r : Fin n} {B : Finset (Fin (n+1))} (hB : B.Nonempty) (hU : r ∉ U)
    (hT : Fin.last n ∉ B) (hd : Disjoint B (Family.lift U))
    (hConst : ∀ P ∈ (L.step i).C, Family.lift P ⊆ B ∨ Disjoint (Family.lift P) B)
    (hEdge : ∀ u v, s(u,v) ∈ C.tree (L.site i) →
      (L.site i).childAt u ∈ (L.step i).C → (L.site i).childAt v ∈ (L.step i).C →
      (Family.lift ((L.site i).childAt u) ⊆ B ↔ Family.lift ((L.site i).childAt v) ⊆ B)) :
    1 ≤ pairSum (splitPoint x r) B (Family.lift U ∪ B)ᶜ := by
  obtain ⟨j,hj,hprice⟩ := hs
  have he := L.no_repeat hu hj
  subst j
  have hdis : Disjoint U ((L.step i).C.biUnion id) := by
    rcases mem_insert.mp hu with h|h
    · rw [h]; exact L.principal_disjoint_U i
    rw [mem_singleton.mp h]; exact L.principal_disjoint_V i
  let R := L.site i
  let s := L.step i
  let side := fun P => P ∈ s.C ∧ Family.lift P ⊆ B
  have hcut (u v) (h : s(u,v) ∈ C.tree R) (hs : R.childAt u ∈ s.rest)
      (ht : R.childAt v ∈ s.rest) : side (R.childAt u) ↔ side (R.childAt v) := by
    have he : (remaining R.graph s.rest).Adj (R.childAt u) (R.childAt v) :=
      ⟨R.mem_fullEdges.mp ((C.forest R).sub h),hs,ht⟩
    have hc : R.childAt u ∈ s.C ↔ R.childAt v ∈ s.C := by
      constructor
      · intro h
        rw [Bands.Region.Step.cluster_at (L.avail i).principal h]
        exact mem_cluster.mpr ⟨ht,he.reachable⟩
      intro h
      rw [Bands.Region.Step.cluster_at (L.avail i).principal h]
      exact mem_cluster.mpr ⟨hs,he.reachable.symm⟩
    exact ⟨fun h₁ => ⟨hc.mp h₁.1,(hEdge u v h h₁.1 (hc.mp h₁.1)).mp h₁.2⟩,
      fun h₁ => ⟨hc.mpr h₁.1,(hEdge u v h (hc.mpr h₁.1) h₁.1).mpr h₁.2⟩⟩
  refine Stop.split_floor hx hU hdis hprice hB hT hd.symm ?_
  by_cases h : ∃ P ∈ s.C, Family.lift P ⊆ B
  · obtain ⟨P,hP,hpb⟩ := h
    left
    intro u hu
    obtain ⟨v,hv,rfl⟩ := Family.mem_lift.mp hu
    obtain ⟨A,hA,hvA⟩ := mem_biUnion.mp hv
    have ha := (rev.principal_uniform (L.in_plan i) side hcut hP hA).mp ⟨hP,hpb⟩
    exact ha.2 (Family.mem_lift.mpr ⟨v,hvA,rfl⟩)
  right
  refine disjoint_left.mpr fun u hub hu => ?_
  obtain ⟨v,hv,rfl⟩ := Family.mem_lift.mp hu
  obtain ⟨A,hA,hvA⟩ := mem_biUnion.mp hv
  have hh := (hConst A hA).resolve_left (fun hh => h ⟨A,hA,hh⟩)
  exact disjoint_left.mp hh (Family.mem_lift.mpr ⟨v,hvA,rfl⟩) hub

end Reservations.Assembly
