import CloudFlexOriginal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Insensitivity to edge order and endpoint order

The implementation generates both orientations. It therefore works
with the raw endpoint order of the binary input, without reproducing
the arbitrary lift from an unordered pair in the mathematical model.
-/
noncomputable section
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut HeadSite
open scoped Classical
set_option maxHeartbeats 600000

theorem clear_oriented (r : ℕ) (J : List Link) :
    oriented (J.map (clearRoot r)) = (oriented J).map (clearRoot r) := by
  induction J with
  | nil => rfl
  | cons v J ih =>
    change clearRoot r v :: ((clearRoot r v).1.swap,(clearRoot r v).2) ::
      oriented (J.map (clearRoot r)) = clearRoot r v :: clearRoot r (v.1.swap,v.2) ::
      (oriented J).map (clearRoot r)
    rw [ih]
    rcases v with ⟨⟨U,V⟩,X⟩
    dsimp only [clearRoot,Prod.swap]
    rw [Bool.or_comm (V.contains r) (U.contains r)]
    split <;> rfl

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    {hn : 0 < n} {C : ChildTrees d} {r : Fin n}
    {por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ}

theorem Routed.perm {U V : List Route} (h : Routed hn C por r U) (he : V.Perm U) :
    Routed hn C por r V := by
  obtain ⟨I,f,hi,hfull,rfl,hf⟩ := h
  have hp : Relation.Comp (· = List.map f ·) List.Perm V I := by
    rw [List.eq_map_comp_perm]
    exact he
  obtain ⟨I',e,hp⟩ := hp
  refine ⟨I',f,hp.nodup_iff.mpr hi,?_,e,hf⟩
  ext i
  rw [List.mem_toFinset,hp.mem_iff,← List.mem_toFinset,hfull]

variable {hx : x ∈ subtourLP n} {hc : IsMetric c}
    {K₀ : Finset (Label n)} {hK : IsKruskal (-c) K₀}
    {M : Priority} {Z : Finset (Finset (Fin n))}

local notation "ℱ" => portionAt (T:=T) C (everyEdge d hx) hc hK

theorem OriginalsEither.routed {J : List Link} (h : OriginalsEither C J)
    (hz : ∀ B, B ∈ Z ↔ ∃ q ∈ M.2, members n q = B)
    (hmode : Convention hn C (ℱ) r M Z)
    {X : Cells} (hx' : ListsFamily (ofBands d hn) X) (ho : FamilyOrder hn C (ℱ) r M Z X) :
    Routed hn C (ℱ) r (rawRoutes n r.val M X (J.map (clearRoot r.val))) := by
  obtain ⟨J',hj,he⟩ := h.direct
  apply (rawRoutes_spec hn C (ℱ) r M Z hz hmode hx' ho (hj.clear r)).perm
  unfold rawRoutes initialRoutes routes
  rw [clear_oriented,clear_oriented]
  exact (((he.map _).map _).map _).map _

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.OriginalsEither.routed
