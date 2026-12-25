import Reservations.SiteAccessLedger
import Reservations.SitePairQuota
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The reserved pair orientation in the actual child tree
At the receiving end only an edge to an activated opposite end
is counted. A cleared pair uses the four-unit root allowance.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Laminar.HeadSite.Access
set_option maxHeartbeats 3300000
set_option maxRecDepth 5300
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : d.Schedules hx) (rx : RationalData x)
local notation "𝕣" => Fin.last n

def activated (U : Piece (n+1)) :=
  ∃ i, U ∈ (L.step i).ends ∧ enabled L rx i U

theorem activated_iff (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    activated L rx U ↔ enabled L rx i U := by
  constructor
  · rintro ⟨j,hj,h⟩
    rw [← L.no_repeat hj hu]
    exact h
  exact fun h => ⟨i,hu,h⟩

variable {L} {C : ChildTrees d} {Z : SiteRequests L}

theorem grant_pair (P : pairCovered L rx C) (i : Fin L.m) {U : Piece (n+1)}
    (hu : U ∈ (L.step i).ends) (hr : 𝕣 ∉ largerEnd L i) :
    pairPortion L rx i U ≤ grant C L 𝕣 (activated L rx) U := by
  by_cases hh : upperPair L rx i ∧ U = smallerEnd L i
  swap
  · rw [pairPortion,ite_eq_right hh]
    exact grant_nn C L 𝕣 (activated L rx) _
  obtain ⟨ho,rfl⟩ := hh
  obtain ⟨e,he,hv⟩ := P i ho
  let A := C.adj (L.site i) e
  let R (V : Piece (n+1)) := V ∈ L.removals ∧ 𝕣 ∉ V ∧ activated L rx V
  have ha := (largerEnd_spec L i).1
  have hseen : R (largerEnd L i) :=
    ⟨mem_biUnion.mpr ⟨i,mem_univ _,ha⟩,hr,⟨i,ha,ho,rfl⟩⟩
  rw [grant,HeadSite.at_child C _ (L.removal_parent i hu)]
  refine le_trans ?_ (single_le_sum (f := fun e => HeadSite.edgeCredit (smallerEnd L i)
    (C.adj (L.site i) e) R) (fun e _ => HeadSite.edge_nn _ hx _ _) (mem_univ e))
  have hm : pairPortion L rx i (smallerEnd L i) ≤ HeadSite.volume A := by
    rw [allMass_link] at hv
    exact hv
  refine hm.trans ?_
  change HeadSite.volume A ≤ HeadSite.edgeCredit _ A _
  have h0 := HeadSite.volume_nn hx A
  change s(A.U,A.V) = _ at he
  rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [HeadSite.edgeCredit,ite_eq_left ⟨h₁,h₂.symm ▸ hseen⟩]
    exact le_add_of_nonneg_right (by split; exacts [h0,le_rfl])
  rw [HeadSite.edgeCredit,ite_eq_left (show A.V = smallerEnd L i ∧ R A.U from
    ⟨h₂,h₁.symm ▸ hseen⟩)]
  exact le_add_of_nonneg_left (by split; exacts [h0,le_rfl])

namespace SiteRequests.Selection
variable (H : Z.Selection)
  (E : H.plan.Placed C) {a : Fin L.m → ℝ} (ha : FarDirections L a)

include E ha in
theorem cap_pair :
    H.PairCap (farPortion L a) (pairPortion L rx) := by
  intro i U hu
  exact ⟨pair_quota rx H E ha i hu,pair_range rx H E i hu⟩

end SiteRequests.Selection

namespace SiteRequests
variable (Z : SiteRequests L)

def pairIncoming (i : Fin L.m) (U : Piece (n+1)) :=
  if 𝕣 ∈ U then 0 else Z.incoming i U +
    (if 𝕣 ∈ largerEnd L i then 0 else pairPortion L rx i U)

def pairAt (U : Piece (n+1)) :=
  ∑ i : Fin L.m, if U ∈ (L.step i).ends then Z.pairIncoming rx i U else 0

theorem pairAt_eq (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    Z.pairAt rx U = Z.pairIncoming rx i U := by
  rw [pairAt,sum_eq_single_of_mem i (mem_univ _),ite_eq_left hu]
  exact fun j _ hj => ite_eq_right fun h => hj (L.no_repeat h hu)

namespace Selection
variable {Z} (H : Z.Selection) (E : H.plan.Placed C)
  {far : Fin L.m → Piece (n+1) → ℝ} (K : H.Additional C far)
  (cap : H.PairCap far (pairPortion L rx)) (P : pairCovered L rx C)

include E cap P in
theorem enabled_valid :
    FinalCredit C L (Z.pairAt rx) (activated L rx) := by
  intro U hu
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
  rw [pairAt_eq rx Z i hi,pairIncoming]
  by_cases hr : 𝕣 ∈ U
  · rw [ite_eq_left hr]
    exact ⟨le_rfl,support_floor C L 𝕣 _ _,.inl rfl,fun _ => rfl⟩
  rw [ite_eq_right hr]
  have hO : Z.incoming i U ≤ HeadSite.outbound C L U := by
    rw [HeadSite.outbound_at C L (L.removal_parent i hi)]
    exact (Z.incoming_bounds i U).2.trans
      ((max_le (H.outgoing_nn i U) (H.assigned_le i hi)).trans (H.outgoing_paid E i U))
  by_cases hs : 𝕣 ∈ largerEnd L i
  · rw [ite_eq_left hs,add_zero]
    have hR := (H.targetValid E U (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)).2.2
    rw [targetAt_eq Z i hi] at hR
    exact ⟨(Z.incoming_bounds i U).1,hO.trans (le_add_of_nonneg_right (grant_nn C L 𝕣 _ _)),
      hR,fun h => (hr h).elim⟩
  rw [ite_eq_right hs]
  exact ⟨add_nonneg (Z.incoming_bounds i U).1 (pairPortion_bounds L rx i U).1,
    add_le_add hO (grant_pair rx P i hi hs),(cap i hi).2,fun h => (hr h).elim⟩

end Selection
end SiteRequests
end Reservations.Assembly
#print axioms Reservations.Assembly.SiteRequests.Selection.enabled_valid
