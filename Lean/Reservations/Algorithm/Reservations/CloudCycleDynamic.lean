import Reservations.CloudAcyclicPrereq
import Reservations.CloudAcyclicProjection
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Testing the member whose final contacts have already been connected. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Triangle
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Discount.Cutoff Bands.Residual RecursiveTSP.Price.Exposure
open Route
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {R : d.Region} {i j : Fin L.m} {U V X Y Z : Piece (n+1)}
  {A S : Finset (Fin L.m)} {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ}
  {u v : Fin (n+1)} {e : Label (n+1)}

variable {ext : Fin L.m → Label (n+1)} {F₀ : Finset (Fin L.m)}

def TopOwn (L : d.Schedules hx) (i : Fin L.m) (U : Piece (n+1)) : Prop :=
  ∀ X ∈ L.finalContactsAt i U, ∀ Y ∈ L.finalContactsAt i U,
    part L (Route.top L i) X = part L (Route.top L i) Y

def PrimaryOwn (L : d.Schedules hx) (F₀ : Finset (Fin L.m)) (i : Fin L.m) : Prop :=
  TopOwn L i (primaryEnd L F₀ i)

theorem component_part (hU : U ∈ (L.localPlan (L.site i)).final)
    (hV : V ∈ (L.localPlan (L.site i)).final)
    (same : finalKey L (L.site i) U = finalKey L (L.site i) V) :
    part L (Route.top L i) U = part L (Route.top L i) V := by
  have hu := CutTree.tip_mem hU
  have hv := CutTree.tip_mem hV
  rw [part_eq (top_band L i) (i:=i) rfl (final_cell hU).1 hu,
    part_eq (top_band L i) (i:=i) rfl (final_cell hV).1 hv]
  exact span_eq_iff.mpr (final_prefix (i:=i) rfl hU hV hu hv same)

theorem regular_primary (full : (L.localPlan (L.site i)).Full) (far : farClass L i)
    (regular : ¬ Exceptional L i (finalKey L (L.site i))) :
    TopOwn L i (L.U i) ∨ TopOwn L i (L.V i) := by
  let X := chooseAnchor far full (show L.U i ∈ (L.step i).ends from mem_insert_self ..)
  let Y := chooseAnchor far full (show L.V i ∈ (L.step i).ends from
    mem_insert_of_mem (mem_singleton_self _))
  let f := finalKey L (L.site i)
  by_cases hit : ∃ B ∈ L.finalContactsAt i (L.U i), f B = f Y.A
  · obtain ⟨B,hB,e⟩ := hit
    have lock := (Bypass.lock_V Y far full (top_band L i) hB
      (component_part (i:=i) (mem_filter.mp Y.final).2 (mem_filter.mp hB).2 e.symm)).own
    exact .inr fun P hP Q hQ => (lock P hP).trans (lock Q hQ).symm
  have branch (B) (hB : B ∈ L.finalContactsAt i (L.U i)) : f X.A = f B := by
    by_contra e
    exact regular ⟨X,Y,B,mem_union_left _ hB,e,fun eq => hit ⟨B,hB,eq.symm⟩⟩
  left
  intro P hP Q hQ
  exact component_part (i:=i) (mem_filter.mp hP).2 (mem_filter.mp hQ).2
    ((branch P hP).symm.trans (branch Q hQ))

theorem own_primary (full : ∀ R, (L.localPlan R).Full) (far : ∀ i ∈ S, farClass L i)
    (regular : ∀ i ∈ S, ¬ Exceptional L i (finalKey L (L.site i))) :
    ∃ F₀, ∀ i ∈ S, PrimaryOwn L F₀ i := by
  let F₀ := S.filter fun i => TopOwn L i (L.V i)
  refine ⟨F₀,?_⟩
  intro i hi
  rw [PrimaryOwn,primaryEnd]
  split
  next h => exact (mem_filter.mp h).2
  next h =>
    exact (regular_primary (full _) (far i hi) (regular i hi)).resolve_right
      fun k => h (mem_filter.mpr ⟨hi,k⟩)

theorem dynamic_reach (hT : Bands.Greedy L.priorityKey T)
    (full : (L.localPlan (L.site i)).Full) (far : farClass L i) (own : PrimaryOwn L F₀ i)
    (ends : ∀ j ∈ A, EndsAt L j (ext j)) (sub : A ⊆ S) (hi : i ∈ A) :
    ∃ Z : Piece (n+1), (∀ x ∈ Z, ∀ y ∈ Z,
      (edgeGraph (prereq L T S A ext F₀ (L.site i).level i ∪
        L.cables (A.filter fun k => k < i) ext (L.site i).level)).Reachable x y) ∧
      ∀ X ∈ L.finalContactsAt i
        (if revertSide L T S A ext F₀ i then otherEnd L F₀ i else primaryEnd L F₀ i), X ⊆ Z := by
  let F := L.finalContactsAt i
    (if revertSide L T S A ext F₀ i then otherEnd L F₀ i else primaryEnd L F₀ i)
  refine ⟨F.biUnion id,?_,fun X hX z hz => mem_biUnion.mpr ⟨X,hX,hz⟩⟩
  intro a ha b hb
  obtain ⟨P,hP,ha⟩ := mem_biUnion.mp ha
  obtain ⟨Q,hQ,hb⟩ := mem_biUnion.mp hb
  dsimp only [F,id] at hP hQ ha hb
  by_cases h : revertSide L T S A ext F₀ i
  · rw [ite_eq_left h] at hP hQ
    obtain ⟨Y,meet⟩ := h
    have all := opposite_contacts hT far full (chosen_ends L F₀ i) Y
      board_lower board_upper (fun j hj => (mem_filter.mp hj).2)
      (fun j hj => ends j (mem_filter.mp hj).1) meet
    have y := CutTree.tip_mem (mem_filter.mp Y.final).2
    exact ((all P hP _ ha _ y).symm.trans (all Q hQ _ hb _ y)).mono
      (edgeGraph_mono (union_subset_union front_prereq Subset.rfl))
  rw [ite_eq_right h] at hP hQ
  have eq := own P hP Q hQ
  rw [part_eq (top_band L i) (i:=i) rfl (final_cell (mem_filter.mp hP).2).1 ha,
    part_eq (top_band L i) (i:=i) rfl (final_cell (mem_filter.mp hQ).2).1 hb] at eq
  exact (subspine_reach hT hP hQ ha hb (span_eq_iff.mp eq)).mono
    (edgeGraph_mono ((path_prereq (sub hi) h).trans subset_union_left))

end Reservations.Manuscript.Sparse.Triangle
#print axioms Reservations.Manuscript.Sparse.Triangle.own_primary
#print axioms Reservations.Manuscript.Sparse.Triangle.dynamic_reach
