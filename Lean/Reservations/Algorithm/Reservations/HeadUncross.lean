import Reservations.HeadComparable
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The crossing cuts and exterior transfer in Lemma `head:ancestor`

All four parts and all capacities are taken in the original subtour
solution. The numerical result `Cell.ancestor_amount` can use these
bounds in either orientation of the two sides.
-/

noncomputable section
namespace Reservations.Laminar.HeadTripod.Witness
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 500000

variable {n : ℕ} {x : Vec n} {A I D : Finset (Fin n)} {r : Fin n}

theorem transfer (hx : x ∈ subtourLP n) (h : Admissible.Side x D r I)
    (hd : D ⊆ A) (hi : (I \ A).Nonempty) :
    Admissible.Side x A r (I \ A) := by
  refine ⟨hi,sdiff_disjoint,fun hr => h.root (mem_sdiff.mp hr).1,?_⟩
  have hsub : (A ∪ (I \ A))ᶜ ⊆ (D ∪ I)ᶜ := by
    intro v hv
    have h1 : v ∉ A := fun ha => mem_compl.mp hv (mem_union_left _ ha)
    refine mem_compl.mpr fun h' => ?_
    rcases mem_union.mp h' with hvd|hvi
    · exact h1 (hd hvd)
    · exact mem_compl.mp hv (mem_union_right _ (mem_sdiff.mpr ⟨hvi,h1⟩))
  refine lt_of_le_of_lt ?_ h.small
  have hm := Admissible.pair_mono hx ((A ∪ (I \ A))ᶜ) (show I \ A ⊆ I from sdiff_subset)
  rw [pairSum_comm x _ (I \ A),pairSum_comm x _ I] at hm
  exact hm.trans (Admissible.pair_mono hx I hsub)

theorem left_mono (hx : x ∈ subtourLP n) (h : D ⊆ A) (B : Finset (Fin n)) :
    pairSum x D B ≤ pairSum x A B := by
  rw [pairSum_comm x D B,pairSum_comm x A B]
  exact Admissible.pair_mono hx B h

/-- The unconditional ancestor bound by the original parent's exterior. -/
theorem exterior_parent (hx : x ∈ subtourLP n) {P : Finset (Fin n)} (hp : P ⊆ A) :
    pairSum x D (I \ A) ≤ pairSum x D Pᶜ :=
  Admissible.pair_mono hx D fun _ h => mem_compl.mpr fun v => (mem_sdiff.mp h).2 (hp v)

structure Four (x : Vec n) (A I : Finset (Fin n)) : Prop where
  diagonal : pairSum x (A ∩ I) (A ∪ I)ᶜ ≤ ((cutSum x A - 2) + (cutSum x I - 2))/2
  off : pairSum x (A \ I) (I \ A) ≤ ((cutSum x A - 2) + (cutSum x I - 2))/2
  inside : 1 - (cutSum x I - 2)/2 ≤ pairSum x (A ∩ I) (I \ A)
  outside : 1 - (cutSum x I - 2)/2 ≤ pairSum x (A \ I) (A ∪ I)ᶜ
  total : (pairSum x A (I \ A)-1) + (pairSum x A (A ∪ I)ᶜ-1) = cutSum x A - 2
  forward : (pairSum x A (I \ A)-1) + pairSum x (A ∩ I) (A ∪ I)ᶜ ≤
    cutSum x A - 2 + (cutSum x I - 2)/2
  reverse : (pairSum x A (A ∪ I)ᶜ-1) + pairSum x (A \ I) (I \ A) ≤
    cutSum x A - 2 + (cutSum x I - 2)/2

theorem four (hx : x ∈ subtourLP n) (hA : r ∉ A) (hI : r ∉ I)
    (hs : (A ∩ I).Nonempty) (hz : (A \ I).Nonempty) (hu : (I \ A).Nonempty) : Four x A I := by
  let S := A ∩ I
  let Z := A \ I
  let U := I \ A
  let Y := (A ∪ I)ᶜ
  have sz : Disjoint S Z := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2
  have su : Disjoint S U := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).1
  have sy : Disjoint S Y := disjoint_left.mpr fun _ h h' =>
    (mem_compl.mp h') (mem_union_left _ (mem_inter.mp h).1)
  have zu : Disjoint Z U := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_sdiff.mp h).1
  have zy : Disjoint Z Y := disjoint_left.mpr fun _ h h' =>
    (mem_compl.mp h') (mem_union_left _ (mem_sdiff.mp h).1)
  have uy : Disjoint U Y := disjoint_left.mpr fun _ h h' =>
    (mem_compl.mp h') (mem_union_right _ (mem_sdiff.mp h).1)
  have ea : A = S ∪ Z := by ext; simp only [S,Z,mem_union,mem_inter,mem_sdiff]; tauto
  have ei : I = S ∪ U := by ext; simp only [S,U,mem_union,mem_inter,mem_sdiff]; tauto
  have s0 := Admissible.cut_ge hx (S := S) hs (r := r) (fun h => hA (mem_inter.mp h).1)
  have z0 := Admissible.cut_ge hx (S := Z) hz (r := r) (fun h => hA (mem_sdiff.mp h).1)
  have u0 := Admissible.cut_ge hx (S := U) hu (r := r) (fun h => hI (mem_sdiff.mp h).1)
  obtain ⟨v,hv⟩ := hs
  have y0 := Admissible.cut_ge hx (S := Y) (r := v)
    ⟨r,mem_compl.mpr (fun h => (mem_union.mp h).elim hA hI)⟩
    (fun h => mem_compl.mp h (mem_union_left _ (mem_inter.mp hv).1))
  have cs := Admissible.cut_three (x := x) zu zy uy (show Sᶜ = Z ∪ U ∪ Y by
    ext; simp only [S,Z,U,Y,mem_compl,mem_inter,mem_union,mem_sdiff]; tauto)
  have cz := Admissible.cut_three (x := x) su sy uy (show Zᶜ = S ∪ U ∪ Y by
    ext; simp only [S,Z,U,Y,mem_compl,mem_inter,mem_union,mem_sdiff]; tauto)
  have cu := Admissible.cut_three (x := x) sz sy zy (show Uᶜ = S ∪ Z ∪ Y by
    ext; simp only [S,Z,U,Y,mem_compl,mem_inter,mem_union,mem_sdiff]; tauto)
  have cy := Admissible.cut_three (x := x) sz su zu (show Yᶜ = S ∪ Z ∪ U by
    ext; simp only [S,Z,U,Y,mem_compl,mem_inter,mem_union,mem_sdiff]; tauto)
  have ca := Admissible.cut_two (x := x) uy (show Aᶜ = U ∪ Y by
    ext; simp only [U,Y,mem_compl,mem_union,mem_sdiff]; tauto)
  have ci := Admissible.cut_two (x := x) zy (show Iᶜ = Z ∪ Y by
    ext; simp only [Z,Y,mem_compl,mem_union,mem_sdiff]; tauto)
  have au : pairSum x A U = pairSum x S U + pairSum x Z U := by
    rw [ea,pairSum_union_left x _ sz]
  have ay : pairSum x A Y = pairSum x S Y + pairSum x Z Y := by
    rw [ea,pairSum_union_left x _ sz]
  have iz : pairSum x I Z = pairSum x S Z + pairSum x U Z := by
    rw [ei,pairSum_union_left x _ su]
  have iy : pairSum x I Y = pairSum x S Y + pairSum x U Y := by
    rw [ei,pairSum_union_left x _ su]
  rw [pairSum_comm x Z S] at cz
  rw [pairSum_comm x U S,pairSum_comm x U Z] at cu
  rw [pairSum_comm x Y S,pairSum_comm x Y Z,pairSum_comm x Y U] at cy
  rw [pairSum_comm x U Z] at iz
  constructor
  · linarith only [ca,ci,au,ay,iz,iy,cz,cu,z0,u0]
  · linarith only [ca,ci,au,ay,iz,iy,cs,cy,s0,y0]
  · linarith only [ci,iz,iy,cs,cu,s0,u0]
  · linarith only [ci,iz,iy,cz,cy,z0,y0]
  · linarith only [ca]
  · linarith only [ca,ay,ci,iz,iy,cz,cy,z0,y0]
  · linarith only [ca,au,ci,iz,iy,cs,cu,s0,u0]

/-- In particular this handles the second uncrossing at the crossing pole.
Here D is inside A, and W may be any subset of the outside part of I. -/
theorem cross_bound (hx : x ∈ subtourLP n) (hA : r ∉ A) (hI : r ∉ I)
    (hs : (A ∩ I).Nonempty) (hd : D.Nonempty) (hsub : D ⊆ A \ I)
    {W : Finset (Fin n)} (hw : W ⊆ I \ A) :
    pairSum x D W ≤ ((cutSum x A - 2) + (cutSum x I - 2))/2 := by
  rcases W.eq_empty_or_nonempty with h|h
  · rw [h]
    have nA := Admissible.cut_ge hx (r := r) (S := A) (hs.mono inter_subset_left) hA
    have nI := Admissible.cut_ge hx (r := r) (S := I) (hs.mono inter_subset_right) hI
    simp only [pairSum,sum_empty,sum_const_zero]
    linarith
  · exact (left_mono hx hsub W).trans ((Admissible.pair_mono hx (A \ I) hw).trans
      (four hx hA hI hs (hd.mono hsub) (h.mono hw)).off)

end Reservations.Laminar.HeadTripod.Witness
