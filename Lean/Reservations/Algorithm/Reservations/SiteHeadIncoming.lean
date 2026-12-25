import Reservations.SiteHeadPrefix
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Reindexing the supplementary volume by the actual removed children
Each orientation of an attachment is counted once. At a pair of
removed endpoints its two orientations are incoming at opposite ends.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins
set_option maxHeartbeats 4800000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
local notation "𝔼" => everyEdge d hx

theorem paid_volume (j : Fin (Fintype.card C.Edge)) :
    ((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j) =
      if (adjOf C j).accept L then volume (adjOf C j) else 0 := by
  change ∑ e, ((C.fullPrescription T).links L hc hK).portion (Fin.castAdd _ j) e = _
  simp_rw [portion_paid]
  unfold adjOf
  split <;> simp_all only [sum_const_zero,allPortion_mass,volume]

theorem paid_sum (f : Adjacency d → ℝ) :
    (∑ j : Fin (Fintype.card C.Edge), f (adjOf C j)) =
    ∑ R : d.Region, ∑ e : ↥(C.tree R), f (C.adj R e) := by
  let g : C.Edge → ℝ := fun z => f (C.adj z.1 z.2)
  refine ((Fintype.equivFin C.Edge).symm.sum_comp g).trans ?_
  exact Fintype.sum_sigma g

def supplementary (A : Adjacency d) :=
  if A.accept L then 0 else 2 * volume A

theorem total_paid :
    attachmentTotal C L hc hK (T := T) =
    ∑ R : d.Region, R.price * ∑ e : ↥(C.tree R), supplementary L (C.adj R e) := by
  let f (A : Adjacency d) := A.parent.price * supplementary L A
  refine Eq.trans ?_ ((paid_sum C f).trans (sum_congr rfl fun R _ => ?_))
  · unfold attachmentTotal
    rw [Fintype.sum_prod_type,Fin.sum_univ_add]
    have hfree : ∀ k : Fin (zeroEdges c T).card,
        (∑ _b : Bool, ((C.fullPrescription T).links 𝔼 hc hK).s (Fin.natAdd (Fintype.card C.Edge) k) *
        (((C.fullPrescription T).links 𝔼 hc hK).ledger.m (Fin.natAdd (Fintype.card C.Edge) k) -
         ((C.fullPrescription T).links L hc hK).ledger.m (Fin.natAdd (Fintype.card C.Edge) k))) = 0 := by
      intro k
      rw [full_s_free C 𝔼 hc hK (T := T) k]
      simp
    rw [sum_congr rfl fun k _ => hfree k,sum_const_zero,add_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    dsimp only [f]
    erw [paid_volume C 𝔼 hc hK (T := T) j,paid_volume C L hc hK (T := T) j,
      ite_eq_left (every_accept _),paid_price C 𝔼 hc hK (T := T) j]
    unfold supplementary
    split <;> ring
  · rw [mul_sum]
    rfl

theorem one_edge (A : Adjacency d) :
    (∑ U ∈ A.parent.children ∩ L.removals, (edgeCredit U A (fun _ => True) +
      edgeCredit U A (fun V => V ∈ (L.localPlan A.parent).final))) =
      supplementary L A := by
  let S := A.parent.children ∩ L.removals
  have h1 : A.U ∈ S ↔ A.U ∈ L.removals := mem_inter.trans (and_iff_right A.left)
  have h2 : A.V ∈ S ↔ A.V ∈ L.removals := mem_inter.trans (and_iff_right A.right)
  have h3 : A.accept L ↔ A.U ∉ L.removals ∧ A.V ∉ L.removals := by
    simp [Adjacency.accept,Adjacency.endpoints,disjoint_insert_left]
  unfold edgeCredit supplementary
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
  simp only [and_true,ite_and,Finset.sum_ite_eq,
    L.final_iff_not_removed A.left,L.final_iff_not_removed A.right,h3]
  change _ = _
  by_cases hu : A.U ∈ L.removals <;> by_cases hv : A.V ∈ L.removals <;>
    simp [hu,hv,A.left,A.right,mem_inter] <;> ring

theorem total_members :
    attachmentTotal C L hc hK (T := T) =
    ∑ R : d.Region, R.price * ∑ U ∈ R.children ∩ L.removals,
      (incomingCredit C R U + outgoingCredit C L R U) := by
  rw [total_paid]
  refine sum_congr rfl fun R _ => congrArg (R.price * ·) ?_
  unfold incomingCredit outgoingCredit
  simp_rw [← sum_add_distrib]
  rw [sum_comm (s := R.children ∩ L.removals)]
  exact sum_congr rfl fun e _ => (one_edge L (C.adj R e)).symm

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.total_members
