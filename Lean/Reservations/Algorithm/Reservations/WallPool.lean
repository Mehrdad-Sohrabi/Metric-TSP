import Reservations.HeadWitness
import Reservations.SpecialPoolCover
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Construct the special-wall pool on any single split. It uses
exactly the live flexible rows of that split, with their real masses. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 320000
set_option maxRecDepth 8800
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {T K₀ : Finset (Label n)} (hn : 0 < n) (C : ChildTrees d) (L : d.Schedules hx)
    (hc : IsMetric c) (ht : IsKruskal (-c) K₀) (hT : IsKruskal (-c) T)
    (root : Fin n) (rule : RetRule n) (z : ℝ)
local notation "K" => procKeep x root rule z
local notation "top" => procKeep_top x root rule z
local notation "single" => procKeep_single x root rule z
local notation "F" => Ret d hn (K) (top) (single)
local notation "H" => procChainHeads hn C L hc ht hT root rule z
local notation "A" => procChainPool hn C L hc ht hT root rule z
local notation "B" => PoolWallWith hn C L hc ht root (A)
local notation "por" => portionAt (T:=T) C L hc ht
local notation "W" => commonW (T:=T) C L hc ht root
variable {u : (Ret d hn (procKeep x root rule z) (procKeep_top x root rule z) (procKeep_single x root rule z)).Node}
  (w : (Ret d hn (procKeep x root rule z) (procKeep_top x root rule z) (procKeep_single x root rule z)).Child u) (P : d.Region)
  (hw : w.val.val = P.P) {a b : Fin P.children.card}
local notation "S" => flexDirs hn C (por) root (aboveKeep (K) P.P) P.P P a b

include hw in
theorem star {r : HeadTripod.Rows C} (hr : r ∈ S) :
    (starOf hn (keep:=K) (paidAdj C r.1) (W r.1) root r.2).val = P.P := by
  have keep : K P.P := hw ▸ (mem_filter.mp w.val.property).2
  exact (starOf_eq_iff_above hn (single) (paidAdj C r.1) (W r.1) root r.2
    P.upper.nonempty keep).mpr (mem_filter.mp hr).2.1

include hw in
theorem position {r : HeadTripod.Rows C} (hr : r ∈ S) :
    ((H) (Fin.castAdd _ r.1)).owner = u ∧
    ((H) (Fin.castAdd _ r.1)).head r.2 = w.val ∧
    FlexWith hn C L hc ht root (A) (Fin.castAdd _ r.1,r.2) P a b := by
  have hs := star hn C L hc ht root rule z w P hw hr
  obtain ⟨left,right⟩ := (mem_filter.mp hr).2.2
  have sub := starOf_sub hn (hsingle:=single) (paidAdj C r.1) (W r.1) root r.2
  rw [hs] at sub
  have pos := left.trans_le (massIn_mono (paidAdj C r.1)
    (commonW_nonneg (T:=T) C L hc ht root r.1) root r.2 ((regionSide_sub C P a b).trans sub))
  have dst : ((H) (Fin.castAdd _ r.1)).head r.2 = w.val :=
    Subtype.ext ((chainHeads_head_paid hn (keep:=K) (htop:=top) (hsingle:=single)
      C L hc ht hT root r.1 r.2 pos).trans (hs.trans hw.symm))
  have child := ((H) (Fin.castAdd _ r.1)).isChild r.2
  rw [dst] at child
  exact ⟨(F).parent_unique child w.property,dst,
    flexWith_of_flex hn (keep:=K) (htop:=top) (hsingle:=single)
      C L hc ht hT root hs left right⟩

variable (adj : (edgeGraph (C.tree P)).Adj a b)

def wall (hw : w.val.val = P.P) (adj : (edgeGraph (C.tree P)).Adj a b) : B where
  q := u
  w := w
  R := P
  hw := hw
  a := a
  b := b
  hab := (edgeGraph_adj.mp adj).1
  hne := (edgeGraph_adj.mp adj).2
  k := (S).card
  dir i := let r := ((S).equivFin.symm i).val; (Fin.castAdd _ r.1,r.2)
  owner i := (position hn C L hc ht hT root rule z w P hw ((S).equivFin.symm i).property).1
  head i := (position hn C L hc ht hT root rule z w P hw ((S).equivFin.symm i).property).2.1
  flex i := (position hn C L hc ht hT root rule z w P hw ((S).equivFin.symm i).property).2.2

local notation "M" => wall hn C L hc ht hT root rule z w P hw adj

theorem of_mem {r : HeadTripod.Rows C} (hr : r ∈ S) :
    ∃ j, (M).dir j = (Fin.castAdd _ r.1,r.2) := by
  refine ⟨(S).equivFin ⟨r,hr⟩,?_⟩
  simp only [wall,Equiv.symm_apply_apply]

theorem distinct : Function.Injective (M).dir := by
  intro i j he
  apply (S).equivFin.symm.injective
  apply Subtype.ext
  apply Prod.ext
  · exact Fin.ext (congrArg (fun t => t.1.val) he)
  have hh := congrArg Prod.snd he
  exact hh

theorem origin (i : Fin (S).card) :
    (M).opp i = Family.lift (sideOf (paidAdj C ((S).equivFin.symm i).val.1)
      (!((S).equivFin.symm i).val.2)) := by
  apply congrArg Family.lift
  exact chainHeads_side_paid hn (keep:=K) (htop:=top) (hsingle:=single)
    C L hc ht hT root _ _

theorem mass (i : Fin (S).card) :
    (M).mass i = HeadTripod.lands (T:=T) C L hc ht root ((S).equivFin.symm i).val P.P :=
  chainPoolAt_mass hn (keep:=K) (htop:=top) (hsingle:=single) C L hc ht hT root
    (star hn C L hc ht root rule z w P hw ((S).equivFin.symm i).property)

theorem total :
    (∑ i, (M).mass i) = flexTotal hn C (por) root (aboveKeep (K) P.P) P.P P a b := by
  refine (sum_congr rfl (fun i _ => mass hn C L hc ht hT root rule z w P hw adj i)).trans ?_
  exact sum_equivFin (S) (fun r => HeadTripod.lands (T:=T) C L hc ht root r P.P)

private theorem same_filter {α : Type*} {f g : α → Prop}
    (d₁ : DecidablePred f) (d₂ : DecidablePred g) {s : Finset α} (h : ∀ r, f r ↔ g r) :
    @Finset.filter α f d₁ s = @Finset.filter α g d₂ s := by
  have he := funext (fun r => propext (h r))
  subst g
  rw [Subsingleton.elim d₁ d₂]

theorem inside (I : Piece n) :
    (∑ i ∈ univ.filter (fun i => (M).opp i ⊆ Family.lift I), (M).mass i) =
      HeadTripod.Witness.amount (T:=T) hn C L hc ht root (aboveKeep (K) P.P) P a b I := by
  rw [HeadTripod.Witness.amount_original]
  have sh := sum_equivFin_filter (S)
    (fun r => HeadTripod.lands (T:=T) C L hc ht root r P.P)
    (fun r => sideOf (paidAdj C r.1) (!r.2) ⊆ I)
  refine Eq.trans ?_ (sh.trans ?_)
  swap
  · refine sum_congr ?_ (fun _ _ => rfl)
    exact same_filter _ _ fun _ => Iff.rfl
  refine sum_congr ?_ (fun i _ => mass hn C L hc ht hT root rule z w P hw adj i)
  refine same_filter _ _ fun i => ?_
  have e := origin hn C L hc ht hT root rule z w P hw adj i
  exact (iff_of_eq (congrArg (fun U => U ⊆ Family.lift I) e)).trans Family.lift_sub

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.position
#print axioms Reservations.Laminar.ChainWalls.total
#print axioms Reservations.Laminar.ChainWalls.inside
