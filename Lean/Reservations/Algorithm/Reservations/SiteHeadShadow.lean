import Reservations.SiteHeadTable
import Reservations.SiteHeadAmounts
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Equality of the site pools and a comparison with every edge accepted
The auxiliary schedule below is used to evaluate the pools only.
The site's original removal schedule is unchanged for all payments.
The change in the baseline volume is exactly the initial volume of
all supplementary directions, before clearing or loss.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins
set_option maxHeartbeats 4600000
set_option maxRecDepth 5400

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

def everyEdge (d : Bands c x) (hx : x ∈ subtourLP n) : d.Schedules hx :=
  ⟨fun R => ⟨∅,R.children,by simp,by simp,Subset.rfl,by simp,by simp,fun _ hu => .inl hu⟩⟩

local notation "𝔼" => everyEdge d hx

theorem empty_removals : (𝔼).removals = ∅ := by
  refine eq_empty_of_forall_notMem fun U hu => ?_
  obtain ⟨i,_,_⟩ := mem_biUnion.mp hu
  exact notMem_empty (((𝔼).enum i).2.val) ((𝔼).enum i).2.property

theorem every_accept (A : Adjacency d) : A.accept (𝔼) := by
  rw [Adjacency.accept,empty_removals]
  exact disjoint_empty_right _

theorem every_no_attach (i : (Fin (Fintype.card C.Edge + (zeroEdges c T).card))) : ¬ Attach C (𝔼) i := by
  rintro ⟨j,_,h⟩
  exact h (every_accept _)

theorem site_portions :
    sitePortion (T := T) C = portionAt (T := T) C (𝔼) hc hK :=
  funext fun i => sitePortion_eq C (𝔼) hc hK i (every_no_attach C i)

theorem site_heads {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
    (hT : IsKruskal (-c) T) (root : Fin n) :
    paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C
      (sitePortion (T := T) C) hT root =
    paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C (𝔼) hc hK hT root :=
  funext fun i => siteHeads_eq hn C (𝔼) hc hK hT root i (every_no_attach C i)

theorem price_eq : (((C.fullPrescription T).links L hc hK)).s = (((C.fullPrescription T).links (𝔼) hc hK)).s := rfl

def attachmentTotal :=
  ∑ dd : Dir ((Fin (Fintype.card C.Edge + (zeroEdges c T).card))), (((C.fullPrescription T).links (𝔼) hc hK)).s dd.1 * ((((C.fullPrescription T).links (𝔼) hc hK)).ledger.m dd.1 - (((C.fullPrescription T).links L hc hK)).ledger.m dd.1)

theorem site_loss {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
    (hT : IsKruskal (-c) T) (root : Fin n) :
    (sitePool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root).loss
        (((C.fullPrescription T).links L hc hK)).ledger.m =
      (paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C (𝔼) hc hK hT root).loss
        (((C.fullPrescription T).links (𝔼) hc hK)).ledger.m - attachmentTotal C L hc hK (T := T) := by
  have ha : (sitePool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root).a =
      (paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C (𝔼) hc hK hT root).a := by
    change poolFlow root _ (rootFree _ root (sitePortion (T := T) C)) =
      poolFlow root _ (rootFree _ root (portionAt (T := T) C (𝔼) hc hK))
    rw [site_heads hn C hc hK hT root,site_portions C hc hK]
  unfold PrimaryFlow.loss attachmentTotal
  rw [ha,← sum_sub_distrib]
  refine sum_congr rfl fun dd _ => ?_
  rw [price_eq C L hc hK]
  ring

theorem site_sigma (root : Fin n) :
    sigmaPos C L hc hK root (sitePortion (T := T) C) =
    sigmaPos C (𝔼) hc hK root (portionAt (T := T) C (𝔼) hc hK) := by
  unfold sigmaPos
  rw [site_portions C hc hK,price_eq C L hc hK]

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.site_loss
