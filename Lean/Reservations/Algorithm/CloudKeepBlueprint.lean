import CloudKeepArmSearch
import CloudKeepEntries
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The layout names each tree split, two incoming directions with that
common head and one representative of each opposite head. All combinations
are permitted, including two copies of a direction. -/
namespace Reservations.Paper.DirectedLP
open Flex SmallCut Finset Laminar Bands TSPGap Grid

abbrev WallMenu := (ℕ × Flex.Cells) × Sides × Flex.Cells
abbrev Division := Cell × Cell × Cell

def divisions (e : Flex.Record) : List Division := (cuts e.2.1).map fun z => (e.1,z.2)

def armAddresses (n : ℕ) (U : Sides) := (List.range U.length).product (List.range n)

def matching (f : WallMenu) (E : Cell) (p : Pair) :=
  equalCity f.1.1 E (f.2.1.getD p.1 ([],[])).1 && (f.2.2.getD p.1 []).contains p.2

def reps (f : WallMenu) (E : Cell) := (armAddresses f.1.1 f.2.1).filter (matching f E)

def designs (f : WallMenu) (e : Division) : List Blueprint :=
  let R := reps f e.1
  (R.product R).map fun a =>
    ((ownerIndex f.1.1 f.1.2 e.1,(a.1.2,a.2.2)),e.2,a.1.1,a.2.1)

def patterns (n : ℕ) (K : Flex.Cells) (U : Sides) (V : Flex.Cells) (R : List Flex.Record) :=
  (R.flatMap divisions).flatMap (designs ((n,K),U,V))

def enumerate (f : WallMenu) (R : List Flex.Record) :=
  arms f.1.1 f.2.1 (patterns f.1.1 f.1.2 f.2.1 f.2.2 R)

noncomputable section
open Classical Purchase Purchase.Offer RecursiveTSP Cover Twins
set_option maxHeartbeats 750000
set_option maxRecDepth 8100
variable {n m : ℕ} {L : Family n} {U : Sides} {V K : Flex.Cells}
  {heads : Fin m → Heads L} {a : Dir (Fin m) ≃ Fin U.length}
  {p : Pair} {E : Cell} {R : List Flex.Record}
  {c x : Vec n} {d : Bands c x} {C : ChildTrees d} {hn : 0 < n}
  {T : Finset (Label n)} {por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ}
  {r : Fin n} {amount : Piece n → ℝ}

def Backs (heads : Fin m → Heads L) (a : Dir (Fin m) ≃ Fin U.length) (V : Flex.Cells) : Prop :=
  ∀ i, members n (V.getD (a i).val []) = ((heads i.1).head (!i.2)).val

theorem reps_iff (hd : Channels heads U a) (hv : Backs heads (U:=U) a V) :
    p ∈ reps ((n,K),U,V) E ↔
      ∃ i : Dir (Fin m), ∃ y : Fin n, p = ((a i).val,y.val) ∧
        members n E = ((heads i.1).head i.2).val ∧ y ∈ ((heads i.1).head (!i.2)).val := by
  have hr : p ∈ armAddresses n U ↔ p.1 < U.length ∧ p.2 < n := by
    exact (show (p.1,p.2) ∈ List.range U.length ×ˢ List.range n ↔ _ from List.mem_product).trans
      (and_congr List.mem_range List.mem_range)
  simp only [reps,List.mem_filter,hr,matching,Bool.and_eq_true,equalCity_iff,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨h,k⟩,head,back⟩
    obtain ⟨i,he⟩ := a.surjective ⟨_,h⟩
    have val : (a i).val = p.1 := congrArg Fin.val he
    refine ⟨i,⟨_,k⟩,Prod.ext val.symm rfl,?_,?_⟩
    · rw [← (hd i).1,val]
      exact head
    · rw [← hv i,val]
      exact (mem_filter.mpr ⟨mem_univ _,back⟩)
  · rintro ⟨i,y,rfl,head,back⟩
    refine ⟨⟨(a i).isLt,y.isLt⟩,head.trans (hd i).1.symm,?_⟩
    rw [← hv i] at back
    exact (mem_filter.mp back).2

theorem divisions_sound (hr : Flex.Records (T:=T) hn C por r amount R) {e : Division} :
    e ∈ R.flatMap divisions →
      ∃ Q : d.Region, ∃ i j : Fin Q.children.card, s(i,j) ∈ C.tree Q ∧ i ≠ j ∧
        members n e.1 = Q.P ∧ members n e.2.1 = regionSide C Q i j ∧
        members n e.2.2 = regionSide C Q j i := by
  intro he
  obtain ⟨z,hz,he⟩ := List.mem_flatMap.mp he
  obtain ⟨Q,hQ⟩ := hr.sound z hz
  obtain ⟨σ,hσ⟩ := hQ.tree
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  obtain ⟨i,j,rfl,edge,ne⟩ := hσ.listed p hp
  exact ⟨Q,σ i,σ j,edge,ne,hQ.parent,hσ.half_eq i j,hσ.half_eq j i⟩

theorem divisions_complete (hr : Flex.Records (T:=T) hn C por r amount R)
    (Q : d.Region) (i j : Fin Q.children.card) (edge : s(i,j) ∈ C.tree Q) (ne : i ≠ j) :
    ∃ e ∈ R.flatMap divisions, members n e.1 = Q.P ∧ members n e.2.1 = regionSide C Q i j ∧
      members n e.2.2 = regionSide C Q j i := by
  obtain ⟨z,hz,hQ⟩ := hr.complete Q
  obtain ⟨σ,hσ⟩ := hQ.tree
  obtain ⟨a,rfl⟩ := σ.surjective i
  obtain ⟨b,rfl⟩ := σ.surjective j
  have hcut : cut z.2.1 (a.val,b.val) ∈ cuts z.2.1 := List.mem_map.mpr ⟨_,hσ.complete a b edge ne,rfl⟩
  exact ⟨_,List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr ⟨_,hcut,rfl⟩⟩,
    hQ.parent,hσ.half_eq a b,hσ.half_eq b a⟩

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.reps_iff
#print axioms Reservations.Paper.DirectedLP.divisions_complete
