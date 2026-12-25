import Reservations.SiteExtraDirection
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Simultaneous funding of both mate directions
The opposite endpoint is the source of an incoming mate direction.
A pair incident to the root is settled at its root endpoint, so no
incoming mate credit is claimed at such a pair.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Laminar.HeadSite.Access HeadPole
set_option maxHeartbeats 2800000
set_option maxRecDepth 5300
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : d.Schedules hx) {C : ChildTrees d}
  (en : Fin L.m → Piece (n+1) → Prop) (pair : Fin L.m → Piece (n+1) → ℝ)
local notation "𝕣" => Fin.last n

def extraEnabled (U : Piece (n+1)) := ∃ i, U ∈ (L.step i).ends ∧ en i U

def pairCleared (i : Fin L.m) := 𝕣 ∈ L.U i ∨ 𝕣 ∈ L.V i

variable {L}

theorem extra_enabled (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    extraEnabled L en U ↔ en i U := by
  constructor
  · rintro ⟨j,hj,h⟩
    rw [← L.no_repeat hj hu]
    exact h
  exact fun h => ⟨i,hu,h⟩

theorem extra_grant_edge (C : ChildTrees d) (i : Fin L.m) {U V : Piece (n+1)}
    (hu : U ∈ (L.step i).ends) (hv : V ∈ (L.step i).ends) (hr : 𝕣 ∉ V)
    (e : ↥(C.tree (L.site i))) (he : s((C.adj (L.site i) e).U,(C.adj (L.site i) e).V) = s(U,V))
    (he' : pair i U ≤ min 1 (lowAllMass (C.adj (L.site i) e))) (h : en i V) :
    pair i U ≤ grant C L 𝕣 (extraEnabled L en) U := by
  let A := C.adj (L.site i) e
  let R (W : Piece (n+1)) := W ∈ L.removals ∧ 𝕣 ∉ W ∧ extraEnabled L en W
  have hseen : R V := ⟨mem_biUnion.mpr ⟨i,mem_univ _,hv⟩,hr,⟨i,hv,h⟩⟩
  rw [grant,HeadSite.at_child C _ (L.removal_parent i hu)]
  refine le_trans ?_ (single_le_sum (f := fun e => HeadSite.edgeCredit U
    (C.adj (L.site i) e) R) (fun e _ => HeadSite.edge_nn _ hx _ _) (mem_univ e))
  have hm : pair i U ≤ HeadSite.volume A := by
    rw [allMass_link] at he'
    exact he'
  refine hm.trans ?_
  change HeadSite.volume A ≤ HeadSite.edgeCredit _ A _
  have h0 := HeadSite.volume_nn hx A
  change s(A.U,A.V) = _ at he
  rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [HeadSite.edgeCredit,ite_eq_left ⟨h₁,h₂.symm ▸ hseen⟩]
    exact le_add_of_nonneg_right (by split; exacts [h0,le_rfl])
  rw [HeadSite.edgeCredit,ite_eq_left (show A.V = U ∧ R A.U from
    ⟨h₂,h₁.symm ▸ hseen⟩)]
  exact le_add_of_nonneg_left (by split; exacts [h0,le_rfl])

theorem extra_grant (P : pairFound L C en pair) (i : Fin L.m) {U : Piece (n+1)}
    (hu : U ∈ (L.step i).ends) (hr : ¬pairCleared L i) :
    pair i U ≤ grant C L 𝕣 (extraEnabled L en) U := by
  rcases le_or_gt (pair i U) 0 with h|h
  · exact h.trans (grant_nn C L 𝕣 _ _)
  rcases mem_insert.mp hu with hu|hu
  · change U = L.U i at hu
    subst U
    obtain ⟨e,he,hp,_,hh,_⟩ := P i (.inl h)
    exact extra_grant_edge en pair C i (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
      (fun hv => hr (.inr hv)) e he hp (hh h)
  have hu' : U = L.V i := mem_singleton.mp hu
  subst U
  obtain ⟨e,he,_,hp,_,hh⟩ := P i (.inr h)
  exact extra_grant_edge en pair C i (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
    (fun hu => hr (.inl hu)) e (he.trans Sym2.eq_swap) hp (hh h)

namespace SiteRequests
variable (Z : SiteRequests L) (inc : Fin L.m → Piece (n+1) → ℝ)

def extraIncoming (i : Fin L.m) (U : Piece (n+1)) :=
  if 𝕣 ∈ U then 0 else Z.incoming i U + inc i U +
    (if pairCleared L i then 0 else pair i U)

def extraAt (U : Piece (n+1)) :=
  rateMap (L:=L) (Z.extraIncoming pair inc) U

theorem extraAt_eq (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    Z.extraAt pair inc U = Z.extraIncoming pair inc i U :=
  rateMap_eq _ i hu

namespace Selection
variable {Z} (H : Z.Selection) (far : Fin L.m → Piece (n+1) → ℝ)
  (ha : H.LowAdditional C far inc en pair) (P : pairFound L C en pair)

include ha P in
theorem extra_valid :
    FinalCredit C L (Z.extraAt pair inc) (extraEnabled L en) := by
  intro U hu
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
  obtain ⟨hn,hle,_,hvol,hp,_,hord,_⟩ := ha i hi
  rw [extraAt_eq pair Z inc i hi,extraIncoming]
  by_cases hr : 𝕣 ∈ U
  · rw [ite_eq_left hr]
    exact ⟨le_rfl,support_floor C L 𝕣 _ _,.inl rfl,fun _ => rfl⟩
  rw [ite_eq_right hr]
  have hO : Z.incoming i U + inc i U ≤ HeadSite.outbound C L U := by
    rw [HeadSite.outbound_at C L (L.removal_parent i hi)]
    have h := (Z.incoming_bounds i U).2.trans (max_le (H.outgoing_nn i U) (H.assigned_le i hi))
    exact (add_le_add h hle).trans hvol
  have hbase := add_nonneg (Z.incoming_bounds i U).1 hn
  by_cases hs : pairCleared L i
  · rw [ite_eq_left hs,add_zero]
    refine ⟨hbase,hO.trans (le_add_of_nonneg_right (grant_nn C L 𝕣 _ _)),?_,fun h => (hr h).elim⟩
    rcases hord with h|⟨h,k⟩|⟨h,k⟩
    · exact .inl (by linarith only [h,hp,hbase])
    · exact .inr (.inl ⟨h,by linarith only [k,hp]⟩)
    exact .inr (.inr ⟨h,by linarith only [k,hp]⟩)
  rw [ite_eq_right hs]
  exact ⟨add_nonneg hbase hp,add_le_add hO (extra_grant en pair P i hi hs),hord,
    fun h => (hr h).elim⟩

end Selection
end SiteRequests
end Reservations.Assembly
#print axioms Reservations.Assembly.SiteRequests.Selection.extra_valid
