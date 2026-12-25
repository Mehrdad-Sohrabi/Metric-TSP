import CloudCoverHeadList
import CloudCoverRanks
import CloudCoverLayout
import Reservations.SpecialHeads
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Forming the geometric input from the cells retained at one
threshold. Node positions and child positions are independent of
any initial ordering, and duplicate city cells are collapsed first. -/
namespace Reservations.Paper.DirectedLP
open Finset Laminar Flex SmallCut
set_option maxHeartbeats 1700000
set_option maxRecDepth 8500

def atoms (n : ℕ) (U : Cell) := (List.range n).filter (fun i => U.contains i)

def layerOf (n j : ℕ) (T : Tree) : Layer :=
  (j,(List.range T.1.length).map (fun i => (i+1,atoms n (T.1.getD i []))),
   T.2.map (fun p => (p.1+1,p.2+1)))

def zone (n : ℕ) (K : Flex.Cells) (E : Sides) (i : ℕ) :=
  let U := (distinctCells n K).getD i []
  layerOf n i (edgeTable n (K.filter (immediate n K U)) E)

def layers (n : ℕ) (K : Flex.Cells) (E : Sides) :=
  (List.range (distinctCells n K).length).map (zone n K E)

noncomputable section
open Classical
variable {n count : ℕ} {K : Flex.Cells} {E : Sides} {L : Family n}
  {heads : Fin count → Heads L}

theorem atoms_iff (U : Cell) (x : Fin (n+1)) :
    x.val ∈ atoms n U ↔ x ∈ Family.lift (members n U) := by
  rw [Family.mem_lift]
  simp only [atoms,List.mem_filter,List.mem_range,List.contains_iff_mem]
  constructor
  · rintro ⟨lt,mem⟩
    exact ⟨⟨x.val,lt⟩,mem_members.mpr mem,Fin.ext rfl⟩
  · rintro ⟨i,hi,rfl⟩
    have hm := mem_members.mp hi
    exact ⟨i.isLt,hm⟩

theorem localLink_head (hh : ListsHeads heads E) (p : L.Node)
    (g : Enumerated K (fun i : L.Child p => i.val.val)) (i j : L.Child p) :
    localLink n K E (g.id i,g.id j) = true ↔ virtualAdj heads p i j := by
  rw [localLink_iff,hh]
  change (∃ k b, ((heads k).head b).val = members n (K.getD (g.rank i).val []) ∧
    ((heads k).head (!b)).val = members n (K.getD (g.rank j).val [])) ↔ _
  rw [g.get,g.get]
  constructor
  · rintro ⟨k,b,h₁,h₂⟩
    have e : (heads k).head b = i.val := Subtype.ext h₁
    have owner := L.parent_unique ((heads k).isChild b) (e.symm ▸ i.property)
    exact ⟨k,owner,b,e.symm,(Subtype.ext h₂).symm⟩
  · rintro ⟨k,_,b,h₁,h₂⟩
    exact ⟨k,b,congrArg Subtype.val h₁.symm,congrArg Subtype.val h₂.symm⟩

theorem edge_pairs (hh : ListsHeads heads E) (p : L.Node)
    (g : Enumerated (distinctCells n K) (fun i : L.Child p => i.val.val)) (z : Pair) (j : ℕ) :
    z ∈ (layerOf n j (edgeTable n K E)).2.2 ↔
      ∃ v w, virtualAdj heads p v w ∧ (g.id v+1,g.id w+1) = z := by
  rw [layerOf,edgeTable]
  simp only [List.mem_map,List.mem_filter,indices_iff]
  constructor
  · rintro ⟨a,⟨⟨hl,hr⟩,he⟩,rfl⟩
    obtain ⟨v,hv⟩ := g.rank.surjective ⟨a.1,hl⟩
    obtain ⟨w,hw⟩ := g.rank.surjective ⟨a.2,hr⟩
    have lv : g.id v = a.1 := congrArg Fin.val hv
    have lw : g.id w = a.2 := congrArg Fin.val hw
    exact ⟨v,w,(localLink_head hh p g v w).mp (by rw [lv,lw]; exact he),by rw [lv,lw]⟩
  · rintro ⟨v,w,hv,rfl⟩
    exact ⟨(g.id v,g.id w),⟨⟨(g.rank v).isLt,(g.rank w).isLt⟩,(localLink_head hh p g v w).mpr hv⟩,rfl⟩

theorem read_zone (h : ListsFamily L K) (hh : ListsHeads heads E) (p : L.Node) :
    ReadLayer L.cells Fin.val (nodeNumbers h).id
      (fun q => (childNumbers h ((nodeNumbers h).get q)).id) (virtualAdj heads) p
      (zone n K E ((nodeNumbers h).id p)) := by
  let J := K.filter (immediate n K ((distinctCells n K).getD ((nodeNumbers h).id p) []))
  let A := distinctCells n J
  let g : Enumerated A (fun i : L.Child p => i.val.val) :=
    childNumbers h ((nodeNumbers h).get p)
  refine ⟨rfl,?_,?_,fun z => edge_pairs (K:=J) hh p g z _⟩
  · change (((List.range A.length).map (fun i => (i+1,atoms n (A.getD i [])))).map Prod.fst).Perm _
    rw [List.map_map]
    have ht := g.range.map (fun i => i+1)
    rw [List.map_map] at ht
    exact ht
  · intro x k
    change (∃ c ∈ (List.range A.length).map (fun i => (i+1,atoms n (A.getD i []))),
      c.1 = k ∧ x.val ∈ c.2) ↔ _
    constructor
    · rintro ⟨q,hq,he,hat⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have hat := (atoms_iff (A.getD i []) x).mp hat
      obtain ⟨w,hw⟩ := g.rank.surjective ⟨i,hi⟩
      have eq : g.id w = i := congrArg Fin.val hw
      have mem : x ∈ Family.lift w.val.val := by
        rw [←g.get w]
        change x ∈ Family.lift (members n (A.getD (g.id w) []))
        rw [eq]
        exact hat
      exact ⟨w,mem,congrArg Nat.succ eq |>.trans he⟩
    · rintro ⟨i,hx,rfl⟩
      exact ⟨_,List.mem_map.mpr ⟨g.id i,List.mem_range.mpr (g.rank i).isLt,rfl⟩,rfl,by
        apply (atoms_iff (A.getD (g.id i) []) x).mpr
        change x ∈ Family.lift (members n (A.getD (g.rank i).val []))
        rw [g.get i]
        exact hx⟩

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.read_zone
