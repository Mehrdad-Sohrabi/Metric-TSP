import Reservations.CloudRestoreSplit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The reverse-completed covering tree gives the one-block bound
for every retention rule. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 9400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T K₀ : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n}
  (hc : IsMetric c) (hK : IsKruskal (-c) K₀) (hn2 : 2 ≤ n)
  (hT : IsKruskal (-c) T) (root : Fin n)
local notation "sched" => HeadSite.everyEdge d hx
local notation "por" => portionAt (T := T) C (sched) hc hK


open HeadSite Assembly HeadT1
variable (L : d.Schedules hx) {keep : Finset (Fin n) → Prop} {htop : keep univ}
  {hsingle : ∀ v, keep {v}}
local notation "heads₀" => chainHeads hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) C (por) hT root
local notation "HS" => chainHeads_spec hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) C (por) hT root
local notation "DD" => headDiag hn C hc hn2 hT root (HS)
local notation "A₀" => chainPoolAt hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) C (sched) hc hK hT root

theorem intact_paid (l : PrimaryFlow.LabelPart n (Fin (Fintype.card C.Edge + (zeroEdges c T).card)))
    (hp : 0 < (A₀).weight l) :
    ∃ j : Fin (Fintype.card C.Edge), l.1.1 = Fin.castAdd (zeroEdges c T).card j := by
  have hpos : 0 < poolFlow root (heads₀) (rootFree (heads₀) root (por)) l.1 l.2.1 l.2.2 := hp
  obtain ⟨e,he⟩ := poolFlow_pos' hpos
  obtain ⟨h,_,_⟩ := rootFree_pos he
  rw [← site_portions C hc hK] at h
  generalize l.1.1 = i at h ⊢
  induction i using Fin.addCases with
  | left j => exact ⟨j,rfl⟩
  | right k =>
    rw [sitePortion_free] at h
    exact (lt_irrefl _ h).elim

theorem principal_limit (rev : ReverseCover L C) (i : Fin L.m) {U : Piece n}
    (hu : U ∈ (L.step i).ends) (hr : root ∉ U) :
    (A₀).GroupLimit (DD) (Family.lift U)
      (max 0 (cutSum x U - pairSum x U ((L.step i).C.biUnion id) - 1)) := by
  let M := (L.step i).C.biUnion id
  have disj : Disjoint U M := by
    refine disjoint_left.mpr fun v hv hvM => ?_
    obtain ⟨P,hP,hvP⟩ := mem_biUnion.mp hvM
    have hh := (L.avail i).C_sub hP
    have ne : U ≠ P := fun eq => disjoint_left.mp (L.step i).disjoint_ends (eq ▸ hu) hh
    exact disjoint_left.mp ((L.site i).children_disjoint (L.removal_parent i hu)
      ((L.avail i).sub ((L.step i).rest_sub hh)) ne) hv hvP
  have sep : Disjoint (Family.lift U) (pull root M) := by
    rw [← Stop.pull_is_lift hr]
    exact disjoint_left.mpr fun _ e f => disjoint_left.mp disj (mem_pull.mp e) (mem_pull.mp f)
  have he : cutSum (splitPoint x root) (Family.lift U) -
      pairSum (splitPoint x root) (Family.lift U) (pull root M) =
      cutSum x U - pairSum x U M := by
    rw [← Stop.pull_is_lift hr,pull_cut,pull_pair x root U M disj]
  rw [← he]
  refine PrimaryFlow.intact_limit _ _ hx sep ?_
  intro v hv w hw q X valid one l loss side strict
  have vir := diagramWith_virtual hn root (fullLabels d C (T := T)) (HS) hn2 hT hc
  obtain ⟨_,pos,own,_,_⟩ := mem_filter.mp loss
  obtain ⟨j,hj⟩ := intact_paid hn C hc hK hT root
    (keep:=keep) (htop:=htop) (hsingle:=hsingle) l pos
  have hq : q = ((heads₀) l.1.1).owner := by
    simp only [Offer.owned,mem_filter] at own
    exact own.2
  have hside : ((heads₀) l.1.1).side (!l.1.2) = U := by
    apply lift_inj
    rw [← side]
    ext a
    rw [Diagram.tail,Set.mem_toFinset]
    exact Iff.rfl
  rw [hj] at hq hside
  have same := Stop.intact_region (HS) hT hc rev i hu (root:=root) (X:=X)
    valid j (!l.1.2) hq hside (by
      intro a e f
      rw [← side]
      exact Set.mem_toFinset.mpr ((A₀).outer_inside (DD) vir valid one loss e f)) (by
      intro a
      exact ((DD).exterior _).mpr rfl
        (((Ret d hn keep htop hsingle).cells.order _ _).mpr ((DD).below q)
          ((Ret d hn keep htop hsingle).cells.expand_sub (mem_sdiff.mp a).1))) strict
  rcases same with yes|no
  · exact iff_of_true (mem_sdiff.mp (yes hv)).1 (mem_sdiff.mp (yes hw)).1
  exact iff_of_false
    (fun a => disjoint_left.mp no (mem_sdiff.mpr ⟨a,fun g => disjoint_left.mp sep g hv⟩) hv)
    (fun a => disjoint_left.mp no (mem_sdiff.mpr ⟨a,fun g => disjoint_left.mp sep g hw⟩) hw)

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.principal_limit
