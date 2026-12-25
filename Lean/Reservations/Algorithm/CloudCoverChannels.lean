import CloudCoverBoard
import CloudCoverNumber
import Reservations.ThresholdOffer
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Enumerating all primary columns from the head set and the
opposite original side. The owner can be read off from the immediate
retained parent of the head. -/
namespace Reservations.Paper.DirectedLP
open Finset Laminar Flex SmallCut

def ownerIndex (n : ℕ) (K : Flex.Cells) (A : Cell) :=
  let J := distinctCells n K
  ((List.range J.length).filter (fun j => immediate n K (J.getD j []) A)).getD 0 0

abbrev PrimarySlot := ℕ × Pair

def enter (D : Sides) (v : PrimarySlot) :=
  let X := D.getD v.1 ([],[])
  X.1.contains v.2.1 && X.2.contains v.2.2

def slots (n : ℕ) (D : Sides) :=
  (((List.range D.length).product (indices n)).filter (enter D))

def directionList (D : Sides) := (List.range D.length).map (fun k => k+1)

noncomputable section
open Classical Purchase TSPGap
set_option maxHeartbeats 1500000
set_option maxRecDepth 8100
variable {n m : ℕ} {L : Family n} {K : Flex.Cells} {D : Sides}
  {heads : Fin m → Heads L}
  {labels : Fin m → Finset (Label n)}
  {a : Dir (Fin m) ≃ Fin D.length}

theorem ownerIndex_eq (h : ListsFamily L K) {A : Cell} (p : Heads L) (b : Bool)
    (ha : members n A = (p.head b).val) :
    ownerIndex n K A = (nodeNumbers h).id p.owner := by
  let J := distinctCells n K
  let g := nodeNumbers h
  let Y := (List.range J.length).filter fun j => immediate n K (J.getD j []) A
  have mem (j) : j ∈ Y ↔ g.id p.owner = j := by
    rw [List.mem_filter,List.mem_range]
    constructor
    · rintro ⟨hj,hit⟩
      obtain ⟨q,hq⟩ := g.rank.surjective ⟨j,hj⟩
      have e : g.id q = j := congrArg Fin.val hq
      rw [←e] at hit
      have parent := (immediate_iff h (g.get q) ha).mp hit
      exact (congrArg g.id (L.parent_unique (p.isChild b) parent)).trans e
    · rintro rfl
      exact ⟨(g.rank p.owner).isLt,(immediate_iff h (g.get p.owner) ha).mpr (p.isChild b)⟩
  change Y.getD 0 0 = g.id p.owner
  cases e : Y with
  | nil =>
    have ht := (mem _).mpr rfl
    simp [e] at ht
  | cons j _ => exact ((mem j).mp (by simp [e])).symm

def Channels (heads : Fin m → Heads L) (D : Sides)
    (a : Dir (Fin m) ≃ Fin D.length) : Prop :=
  ∀ i, let q := D.getD (a i).val ([],[])
       members n q.1 = ((heads i.1).head i.2).val ∧
       members n q.2 = (heads i.1).side (!i.2)

def CompleteLabels (heads : Fin m → Heads L) (labels : Fin m → Finset (Label n)) : Prop :=
  ∀ i b u v, u ∈ ((heads i).head b).val → v ∈ (heads i).side (!b) → s(u,v) ∈ labels i

def entry (a : Dir (Fin m) ≃ Fin D.length) (j : Primaries heads labels) : PrimarySlot :=
  ((a j.val.1).val,plainPair j.val.2)

theorem directions_listed (a : Dir (Fin m) ≃ Fin D.length) :
    Lists (directionList D) (fun i => (a i).val+1) :=
  (lists_range a).map (fun k => k+1)

theorem slots_listed (h : Channels heads D a) (hc : CompleteLabels heads labels) :
    Lists (slots n D) (fun j : Primaries heads labels => entry a j) := by
  have nd : (slots n D).Nodup := (List.nodup_range.product (indices_nodup n)).filter (enter D)
  apply lists_of_nodup nd
  · intro i j e
    exact Subtype.ext (Prod.ext (a.injective (Fin.ext (congrArg Prod.fst e)))
      (plainPair_inj n (congrArg Prod.snd e)))
  intro v
  have pair : v ∈ (List.range D.length).product (indices n) ↔
      v.1 ∈ List.range D.length ∧ v.2 ∈ indices n :=
    show (v.1,v.2) ∈ List.range D.length ×ˢ indices n ↔ _ from List.mem_product
  rw [slots,List.mem_filter,pair,List.mem_range,indices_iff]
  have valid (i : Dir (Fin m)) (u w : Fin n) :
      enter D ((a i).val,u.val,w.val) = true ↔
        u ∈ ((heads i.1).head i.2).val ∧ w ∈ (heads i.1).side (!i.2) := by
    simp only [enter,Bool.and_eq_true,List.contains_iff_mem,←mem_members (i:=u),
      ←mem_members (i:=w),(h i).1,(h i).2]
  constructor
  · rintro ⟨⟨ht,hu,hv⟩,enterV⟩
    obtain ⟨i,hi⟩ := a.surjective ⟨v.1,ht⟩
    have eq : (a i).val = v.1 := congrArg Fin.val hi
    let x : Fin n := ⟨v.2.1,hu⟩
    let y : Fin n := ⟨v.2.2,hv⟩
    have hit := (valid i x y).mp (by rw [eq];exact enterV)
    exact ⟨⟨(i,x,y),hc _ _ _ _ hit.1 hit.2,hit⟩,Prod.ext eq rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨⟨(a j.val.1).isLt,j.val.2.1.isLt,j.val.2.2.isLt⟩,(valid _ _ _).mpr j.2.2⟩

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.slots_listed
