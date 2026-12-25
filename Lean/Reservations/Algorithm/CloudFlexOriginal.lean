import CloudFlexLinks
import Reservations.SitePaper
import Reservations.SiteHeadShadow
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Recovering whole link masses, then clearing the root

The full list uses all the original portions. It serves both the
incoming volume tests and the live-direction calculation. Only
the latter clears the links touching the root.
-/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut HeadSite
set_option maxHeartbeats 750000

def originalMass (v : Link) : ℚ := (v.2.map fun p => p.2.2).sum

def clearRoot (r : ℕ) (v : Link) : Link :=
  if v.1.1.contains r || v.1.2.contains r then (v.1,[]) else v

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)} (C : ChildTrees d)

structure OriginalFor (j : LinkId C) (v : Link) : Prop where
  left : members n v.1.1 = sideOf (paidAdj C j) false
  right : members n v.1.2 = sideOf (paidAdj C j) true
  portions : RepresentsParts (allPortion (paidAdj C j)) v.2

def Originals (J : List Link) : Prop :=
  ∃ (I : List (LinkId C)) (f : LinkId C → Link), I.Nodup ∧ I.toFinset = univ ∧
    J = I.map f ∧ ∀ j, OriginalFor C j (f j)

def OriginalsEither (J : List Link) : Prop :=
  ∃ (I : List (LinkId C)) (f : LinkId C → Link), I.Nodup ∧ I.toFinset = univ ∧
    J = I.map f ∧ ∀ j, OriginalFor C j (f j) ∨ OriginalFor C j ((f j).1.swap,(f j).2)

variable {C} {j : LinkId C} {v : Link}

theorem OriginalsEither.direct {J : List Link} (h : OriginalsEither C J) :
    ∃ J', Originals C J' ∧ (oriented J).Perm (oriented J') := by
  obtain ⟨I,f,hi,hfull,rfl,hf⟩ := h
  let g := fun i => if OriginalFor C i (f i) then f i else ((f i).1.swap,(f i).2)
  have hg : ∀ i, OriginalFor C i (g i) := by
    intro i
    dsimp only [g]
    split
    · assumption
    · rename_i h
      exact (hf i).resolve_left h
  refine ⟨I.map g,⟨I,g,hi,hfull,rfl,hg⟩,?_⟩
  unfold oriented
  rw [List.flatMap_map,List.flatMap_map]
  apply List.Perm.flatMap_left
  intro i _
  by_cases h : OriginalFor C i (f i)
  · simp only [Function.comp_apply,g,ite_eq_left h]
    exact List.Perm.refl _
  · simp only [Function.comp_apply,g,ite_eq_right h,Prod.swap_swap,Prod.mk.eta]
    exact List.Perm.swap ..

theorem OriginalFor.volume (h : OriginalFor C j v) :
    (originalMass v : ℝ) =
      min 1 ((paidAdj C j).parent.link (paidAdj C j).U (paidAdj C j).V) := by
  obtain ⟨X,e,hx⟩ := h.portions
  rw [originalMass,e,List.map_map,← allPortion_mass (paidAdj C j)]
  have he := hx (fun _ => 1)
  simp only [one_mul] at he
  rw [Rat.cast_list_sum,List.map_map]
  exact he

variable {hx : x ∈ subtourLP n} {hc : IsMetric c}
    {K₀ : Finset (Label n)} {hK : IsKruskal (-c) K₀}

local notation "ℱ" => portionAt (T:=T) C (everyEdge d hx) hc hK

theorem OriginalFor.clear (h : OriginalFor C j v) (r : Fin n) :
    LinkFor C (ℱ) r j (clearRoot r.val v) := by
  have eq : (v.1.1.contains r.val || v.1.2.contains r.val) = true ↔
      r ∈ (paidAdj C j).U ∨ r ∈ (paidAdj C j).V := by
    rw [Bool.or_eq_true,List.contains_iff_mem,List.contains_iff_mem,
      ← mem_members,← mem_members,h.left,h.right]
    rfl
  have ha : (ℱ) (Fin.castAdd _ j) = allPortion (paidAdj C j) := by
    rw [← site_portions C hc hK]
    exact funext (sitePortion_paid (T:=T) C j)
  unfold clearRoot
  split
  · rename_i hb
    have hr := eq.mp hb
    refine ⟨h.left,h.right,[],rfl,?_⟩
    intro g
    simp [paidWeights,clearAt,hr]
  · rename_i hb
    have hr := mt eq.mpr hb
    refine ⟨h.left,h.right,?_⟩
    have hw : paidWeights C (ℱ) r j = allPortion (paidAdj C j) := by
      funext e
      rw [paidWeights,clearAt,ite_eq_right hr,ha]
    rw [hw]
    exact h.portions

theorem Originals.clear {J : List Link} (h : Originals C J) (r : Fin n) :
    ListsLinks C (ℱ) r (J.map (clearRoot r.val)) := by
  obtain ⟨I,f,hi,hfull,rfl,hf⟩ := h
  exact ⟨I,clearRoot r.val ∘ f,hi,hfull,List.map_map,fun i =>
    (hf i).clear (hx:=hx) (hc:=hc) (hK:=hK) (T:=T) r⟩
end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.OriginalFor.volume
#print axioms Reservations.Paper.Flex.Originals.clear
