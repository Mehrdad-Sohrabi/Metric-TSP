import Reservations.WallAdmissible
import Reservations.WallPool
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §8, rule (iii). The opposite cell of each paid direction lies
entirely in the original cities. The complement of the lifted inside
and wall also contains the new copy of the root, which adds no mass.
The original stopping condition therefore pays both sides of every
test in the threshold diagram. -/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 8800

namespace WallCut
variable {n : ℕ} {x : Vec n} {root : Fin n} {D I : Piece n}

theorem missing_lift (hd : root ∉ D) (hi : root ∉ I) :
    Admissible.missing (splitPoint x root) (Family.lift D) (Family.lift I) =
      Admissible.missing x D I := by
  have eq : Twins.incoming x root 1 (Family.lift I) (Family.lift D ∪ Family.lift I) =
      pairSum (splitPoint x root) (Family.lift I) (Family.lift D ∪ Family.lift I)ᶜ := by
    rw [Twins.incoming_eq x root 1 (Family.last_not I),one_mul]
  have image (B : Piece n) : Family.lift B = B.image Fin.castSucc := by
    ext u
    rw [Family.mem_lift,mem_image]
  unfold Admissible.missing
  rw [← eq,image I,image D,union_comm,← image_union,Twins.incoming_old x 1 hi hd,
    one_mul,union_comm I D]

theorem lift_exterior (A D I : Piece n) :
    Family.lift A ⊆ (Family.lift D ∪ Family.lift I)ᶜ ↔ A ⊆ (D ∪ I)ᶜ := by
  constructor
  · intro h u hu
    apply mem_compl.mpr
    intro bad
    apply mem_compl.mp (h (Family.mem_lift.mpr ⟨u,hu,rfl⟩))
    rcases mem_union.mp bad with hd|hi
    · exact mem_union_left _ (Family.mem_lift.mpr ⟨u,hd,rfl⟩)
    exact mem_union_right _ (Family.mem_lift.mpr ⟨u,hi,rfl⟩)
  intro h v hv
  obtain ⟨u,hu,rfl⟩ := Family.mem_lift.mp hv
  apply mem_compl.mpr
  intro bad
  apply mem_compl.mp (h hu)
  rcases mem_union.mp bad with hd|hi
  · obtain ⟨t,ht,he⟩ := Family.mem_lift.mp hd
    exact mem_union_left _ (Fin.castSucc_inj.mp he ▸ ht)
  obtain ⟨t,ht,he⟩ := Family.mem_lift.mp hi
  exact mem_union_right _ (Fin.castSucc_inj.mp he ▸ ht)

end WallCut

namespace ChainWalls
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {T K₀ : Finset (Label n)} (hn : 0 < n) (C : ChildTrees d) (L : d.Schedules hx)
    (hc : IsMetric c) (ht : IsKruskal (-c) K₀) (hT : IsKruskal (-c) T)
    (root : Fin n) (rule : RetRule n) (z : ℝ)
local notation "K" => procKeep x root rule z
local notation "F" => Ret d hn (K) (procKeep_top x root rule z) (procKeep_single x root rule z)
local notation "H" => procChainHeads hn C L hc ht hT root rule z
local notation "spec" => procChainSpec hn C L hc ht hT root rule z
variable {u : (Ret d hn (procKeep x root rule z) (procKeep_top x root rule z)
    (procKeep_single x root rule z)).Node}
  (w : (Ret d hn (procKeep x root rule z) (procKeep_top x root rule z)
    (procKeep_single x root rule z)).Child u) (P : d.Region) (hw : w.val.val = P.P)
  {a b : Fin P.children.card} (adj : (edgeGraph (C.tree P)).Adj a b)
local notation "M" => wall hn C L hc ht hT root rule z w P hw adj
local notation "stop" => HeadTripod.Witness.stop (T:=T) hn C L hc ht root
  (aboveKeep (K) P.P) P a b
local notation "flow" => HeadTripod.Witness.amount (T:=T) hn C L hc ht root
  (aboveKeep (K) P.P) P a b

theorem exterior (I : Piece n) :
    (∑ i ∈ univ.filter (fun i => (M).opp i ⊆ (Family.lift w.val.val ∪ Family.lift I)ᶜ),
      (M).mass i) = flow (P.P ∪ I)ᶜ := by
  refine Eq.trans ?_ (inside hn C L hc ht hT root rule z w P hw adj (P.P ∪ I)ᶜ)
  refine sum_congr ?_ (fun _ _ => rfl)
  ext i
  rw [mem_filter,mem_filter,origin hn C L hc ht hT root rule z w P hw adj i,
    WallCut.lift_exterior,Family.lift_sub,hw]

theorem big3 (hr : root ∉ P.P) (pass : stop) :
    cutSum (splitPoint x root) (Family.lift w.val.val) - 2 ≤ ∑ i, (M).mass i := by
  rw [total hn C L hc ht hT root rule z w P hw adj,hw,cutSum_splitPoint_lift root P.P hr]
  exact pass.1

/-- The two inequalities needed by 'procPoolFlows.nowit3'. -/
theorem nowit3 (hr : root ∉ P.P) (pass : stop) (hn2 : 2 ≤ n)
    (X : ↥(headTests hn C hc hn2 hT root (spec) u))
    (out : X.val.outside = insert w X.val.inside)
    (side : Admissible.Side (splitPoint x root) (Family.lift w.val.val) (Fin.last n)
      ((F).cells.expand X.val.inside)) :
    Admissible.missing (splitPoint x root) (Family.lift w.val.val)
        ((F).cells.expand X.val.inside) ≤
      ∑ i ∈ univ.filter (fun i => (M).opp i ⊆ (F).cells.expand X.val.inside), (M).mass i ∧
    ((cutSum (splitPoint x root) (Family.lift w.val.val) - 2) -
        (cutSum (splitPoint x root) ((F).cells.expand X.val.inside) - 2)) / 2 ≤
      ∑ i ∈ univ.filter (fun i => (M).opp i ⊆
        (Family.lift w.val.val ∪ (F).cells.expand X.val.inside)ᶜ), (M).mass i := by
  have valid := (all_with hn root (fullLabels d C (T:=T)) (spec) hn2 hT hc u X.val).mp
    X.property
  have near : ∀ a ∈ X.val.inside, ∀ e, virtualAdj (H) u a e → e ∈ insert w X.val.inside := by
    rw [← out]
    exact valid.1.near
  have away : root ∉ w.val.val := by rwa [hw]
  let I := WallCut.inner (F) X.val.inside
  have test : HeadTripod.Witness.admissible (d:=d) hn root (aboveKeep (K) P.P) P.P I := by
    have good := WallCut.admissible_inner hn (spec) hT hc w X.val.inside hx away near side
    rw [hw] at good
    exact good
  have full : ¬ HeadTripod.Witness.shortfall (x:=x) P.P (flow) I :=
    fun fail => pass.2 ⟨I,test,fail⟩
  have lift : (F).cells.expand X.val.inside = Family.lift I :=
    (WallCut.lift_inner (F) X.val.inside).symm
  rw [lift,inside hn C L hc ht hT root rule z w P hw adj I,
    exterior hn C L hc ht hT root rule z w P hw adj I,hw,
    WallCut.missing_lift hr test.1.root,cutSum_splitPoint_lift root P.P hr,
    cutSum_splitPoint_lift root I test.1.root]
  exact ⟨le_of_not_gt (fun h => full (.inl h)),le_of_not_gt (fun h => full (.inr h))⟩

end ChainWalls
end Reservations.Laminar
#print axioms Reservations.Laminar.ChainWalls.nowit3
#print axioms Reservations.Laminar.ChainWalls.big3
