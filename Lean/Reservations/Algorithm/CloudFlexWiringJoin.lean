import CloudFlexWiringPairs
import CloudKeepIdentify
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# From regional scans to the common list of paid links

The assembly follows the input order of the regions. Each order gives
a complete enumeration of the common child-tree edges, up to reversal.
-/
noncomputable section
namespace Reservations.Paper.Attach
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Paths.Graphic Assembly
open Bands Bands.Region Grid Laminar SmallCut Flex
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {C : ChildTrees d}
    {I : List d.Region} {V : d.Region → Input}

theorem sigma_univ {α : Type} {β : α → Type} (I : List α) (J : ∀ i, List (β i))
    (hi : I.Nodup) (hall : ∀ i, i ∈ I)
    (hj : ∀ i, (J i).Nodup) (full : ∀ i, ∀ e, e ∈ J i) :
    let L := I.flatMap (fun i => (J i).map (Sigma.mk i))
    L.Nodup ∧ ∀ e, e ∈ L := by
  constructor
  · refine List.nodup_flatMap.mpr ⟨fun i _ => (hj i).map ?_,?_⟩
    · intro a b h
      exact eq_of_heq (Sigma.mk.inj h).2
    · exact hi.imp fun {i j} ne e hi hj => by
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
        obtain ⟨b,_,he⟩ := List.mem_map.mp hj
        exact ne (Sigma.mk.inj he.symm).1
  · rintro ⟨i,e⟩
    exact List.mem_flatMap.mpr ⟨i,hall _,List.mem_map.mpr ⟨e,full i e,rfl⟩⟩

theorem assemble_spec (hi : I.Nodup) (hall : I.toFinset = univ)
    (hv : ∀ R, Result R (V R) (C.tree R)) :
    ReadsTree C (assemble (I.map V)) := by
  choose J f hj hfull hout hp using fun R => (hv R).pairs_spec
  let Y : List C.Edge := I.flatMap (fun R => (J R).map (Sigma.mk R))
  have h : Y.Nodup ∧ ∀ e, e ∈ Y :=
    sigma_univ I J hi (fun R => List.mem_toFinset.mp (by rw [hall]; exact mem_univ _)) hj hfull
  let τ := Fintype.equivFin C.Edge
  let g := fun j : LinkId C => f (τ.symm j).1 (τ.symm j).2
  refine ⟨Y.map τ,g,h.1.map τ.injective,?_,?_,?_⟩
  · ext j
    exact iff_of_true (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨_,h.2 (τ.symm j),τ.apply_symm_apply _⟩)) (mem_univ _)
  · rw [assemble,List.flatMap_map,List.map_map]
    dsimp only [Y]
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro R _
    simp only [Function.comp_apply,hout,List.map_map]
    apply List.map_congr_left
    intro e _
    exact (congrArg (fun a : C.Edge => f a.1 a.2) (τ.symm_apply_apply ⟨R,e⟩)).symm
  · intro j
    obtain ⟨⟨R,e⟩,rfl⟩ := τ.surjective j
    have he : paidAdj C (τ ⟨R,e⟩) = C.adj R e :=
      congrArg (fun a : C.Edge => C.adj a.1 a.2) (τ.symm_apply_apply ⟨R,e⟩)
    rw [he]
    have hg : g (τ ⟨R,e⟩) = f R e :=
      congrArg (fun a : C.Edge => f a.1 a.2) (τ.symm_apply_apply ⟨R,e⟩)
    rw [hg]
    exact Sym2.eq_iff.mp (hp R e)

theorem attachment_machine_spec {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {ι : Type} [Fintype ι] {P : ContactPlan L ι}
    {B : ∀ R, (L.localPlan R).BlockTrees}
    (hi : I.Nodup) (hall : I.toFinset = univ)
    (hv : ∀ R, Matches P B R (V R)) :
    ∃ C : ChildTrees d, ReadsTree C (assemble (I.map V)) ∧ ReverseCover L C ∧
      (∀ R, (L.localPlan R).liftEdges (B R).all ⊆ C.tree R) ∧
      (∀ k, P.onlyOne k → ∃ e ∈ C.tree (L.site k),
        Sym2.map (L.site k).childAt e = s((L.step k).U,(L.step k).V)) ∧
      Nonempty (P.Placed C) := by
  obtain ⟨C,hr,h⟩ := common_cover V hv
  exact ⟨C,assemble_spec hi hall hr,h⟩

end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.attachment_machine_spec
