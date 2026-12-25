import Reservations.SiteStopUnit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Shores and paid directions at a candidate restoration -/
noncomputable section
namespace Reservations.Purchase.Offer.PrimaryFlow
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 2000000

variable {n : ℕ} {I P C : Type} [PartialOrder P] [Fintype P] {V : P → Type}
   {F : Offer n I P C} {H : Cells (Cities n) V} {x c : Edge n → ℝ} {s : I → ℝ}
   [Fintype I] [DecidableEq I] [∀ q, DecidableEq (V q)] [Fintype C]
   (A : PrimaryFlow F x c s) (D : Diagram F H)

theorem payable_shore {l : LabelPart n I} (vir : D.Virtual) (hp : A.Payable D l)
    {U : Finset (Cities n)} (hu : D.tail l.1 = U) :
    ∃ q, ∃ X : Test (V q), X.Valid (D.adj q) ∧ q = F.owner l.1.1 ∧
      (∀ v ∈ H.expand X.outside, v ∉ H.expand X.inside → v ∈ U) ∧
      (H.expand X.inside \ U).Nonempty ∧ Fin.last n ∉ H.expand X.inside \ U ∧
      pairSum (splitPoint x F.root) (H.expand X.inside \ U)
        (U ∪ (H.expand X.inside \ U))ᶜ < 1 := by
  subst U
  have pos := hp.positive
  obtain ⟨q,X,valid,one,loss,hs⟩ := hp
  obtain ⟨_,_,own,inside,_⟩ := mem_filter.mp loss
  refine ⟨q,X,valid,(mem_filter.mp own).2,?_,⟨l.2.1,mem_sdiff.mpr
    ⟨inside,Program.head_out D pos⟩⟩,?_,hs⟩
  · exact fun _ ho hi => Set.mem_toFinset.mpr (A.outer_inside D vir valid one loss ho hi)
  intro h
  exact (D.exterior _).mpr rfl ((H.order _ _).mpr (D.below q) (H.expand_sub (mem_sdiff.mp h).1))

end Reservations.Purchase.Offer.PrimaryFlow

namespace Reservations.Laminar.HeadSite.Access
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1 HeadPole Column
set_option maxHeartbeats 2800000
set_option maxRecDepth 5500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n)
local notation "𝔹" => Fin (Fintype.card C.Edge + Finset.card (zeroEdges c T))

theorem paid_index {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} (hT : IsKruskal (-c) T)
    (erase : Dir 𝔹 → Prop) (l : PrimaryFlow.LabelPart n 𝔹)
    (hp : 0 < ((sitePool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root).erase
      erase).weight l) :
    ∃ j : Fin (Fintype.card C.Edge), l.1.1 = Fin.castAdd (zeroEdges c T).card j := by
  have hpos : 0 < poolFlow root
      (paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C
        (sitePortion (T := T) C) hT root)
      (rootFree (paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C
        (sitePortion (T := T) C) hT root) root (sitePortion (T := T) C)) l.1 l.2.1 l.2.2 :=
    PrimaryFlow.erased_positive _ erase l hp
  obtain ⟨e,he⟩ := poolFlow_pos' hpos
  obtain ⟨h,_,_⟩ := rootFree_pos he
  generalize l.1.1 = i at h ⊢
  induction i using Fin.addCases with
  | left j => exact ⟨j,rfl⟩
  | right k =>
    rw [sitePortion_free] at h
    exact (lt_irrefl _ h).elim

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.paid_index
#print axioms Reservations.Purchase.Offer.PrimaryFlow.payable_shore
