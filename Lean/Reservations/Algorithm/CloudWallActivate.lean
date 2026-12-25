import CloudFlexSetup
import Reservations.ProposalSites
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Two filters for evaluating a proposal. The loss cell deletes the
opposite rows without a partner. The threshold cell also tests whether
the paid walk reaches the region before hitting a retained ancestor. -/
namespace Reservations.Paper.Proposals.Site
open Flex Finset SmallCut TSPGap Laminar Laminar.HeadT1 Laminar.HeadSite
  Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400

def admitted (n r : ℕ) (M : Priority) (en : Cells) (D : Cell) (v : InputRow) :=
  !(Flex.omitted n M.2 D && (Flex.omitted n M.2 v.1.2 &&
    (v.1.2.contains r || !(Flex.omitted n en v.1.2))))

def arrived (n r : ℕ) (M : Priority) (K : Cells) (D : Cell) (v : InputRow) :=
  atWall n D (routeOf n (seed n r M v)) && (K.filter (blocks n D v.1.1)).isEmpty

noncomputable section
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
    {hn : 0 < n+1} {C : ChildTrees d} {hx : x ∈ subtourLP (n+1)} {L : d.Schedules hx}
    {hc : IsMetric c} {K₀ : Finset (Label (n+1))} {hK : IsKruskal (-c) K₀}
    {M : Priority} {i : Rows C} {v : InputRow} {D : Cell} {P : d.Region}
    {K Y : Cells} {keep en : Finset (Fin (n+1)) → Prop}
local notation "ℱ" => portionAt (T:=T) C (everyEdge d hx) hc hK
local notation "r₀" => Fin.last n
local notation "ℒ" => ofBands d hn
local notation "zone" => HeadSite.Access.actual hn C L hc hK (T:=T) en P
variable (hz : ∀ B, B ∈ L.removals ↔ ∃ q ∈ M.2, members (n+1) q = B)
    (hd : members (n+1) D = P.P)
    (h : InputFor hn C (portionAt (T:=T) C (everyEdge d hx) hc hK)
      (Fin.last n) M L.removals i v)
include hz hd h

theorem admitted_iff
    (hy : ∀ B ∈ L.removals, en B ↔ ∃ q ∈ Y, members (n+1) q = B) :
    admitted (n+1) n M Y D v = true ↔ i ∈ (zone).live := by
  have opp : members (n+1) v.1.2 = source C i := h.opposite
  have root : n ∈ v.1.2 ↔ r₀ ∈ source C i := by rw [← opp,mem_members,Fin.val_last]
  simp only [admitted,Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true,
    Bool.or_eq_true,List.contains_iff_mem,root,Flex.omitted_iff,← hz,hd,opp]
  unfold HeadSite.Access.actual
  by_cases hP : P.P ∈ L.removals
  · rw [ite_eq_left hP]
    change _ ↔ i ∈ univ.filter (fun i => ¬HeadSite.Access.withoutPair L r₀ en (source C i))
    rw [mem_filter]
    simp only [mem_univ,true_and,hP,HeadSite.Access.withoutPair]
    by_cases hs : source C i ∈ L.removals
    · rw [hy _ hs]
    simp [hs]
  rw [ite_eq_right hP]
  change _ ↔ i ∈ univ
  simp [hP]

theorem arrived_iff
    (mode : Convention hn C (ℱ) r₀ M L.removals)
    (read : ∀ B, (B ∈ (ℒ).sets ∧ keep B) ↔ ∃ q ∈ K, members (n+1) q = B) :
    arrived (n+1) n M K D v = true ↔
      i ∈ HeadTripod.active (T:=T) hn C (everyEdge d hx) hc hK r₀ keep P := by
  have ne : P.P.Nonempty := P.upper.nonempty
  have row := (seed_spec hn C (ℱ) r₀ M L.removals hz mode h).route hn C (ℱ) r₀
  have hit := atWall_iff hn C (ℱ) r₀ row (D:=D) (hd.symm ▸ ne)
  rw [hd,Fin.val_last] at hit
  simp only [arrived,Bool.and_eq_true,hit,reaching,HeadTripod.active,mem_filter,mem_univ,
    true_and,List.isEmpty_iff,List.filter_eq_nil_iff,blocks_iff,hd,h.start]
  rw [arrival_iff hn _ _ _ _ (aboveKeep_single keep P.P) (aboveKeep_self _ _) ne]
  apply and_congr_right
  intro _
  constructor
  · intro no E he hs hsub hab
    obtain ⟨q,hq,rfl⟩ := (read E).mp ⟨he,(aboveKeep_above ne hs).mp hab⟩
    exact no q hq ⟨hs,hsub⟩
  rintro no q hq ⟨hs,hsub⟩
  obtain ⟨he,keepE⟩ := (read _).mpr ⟨q,hq,rfl⟩
  exact no _ he hs hsub ((aboveKeep_above ne hs).mpr keepE)

end
end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.admitted_iff
#print axioms Reservations.Paper.Proposals.Site.arrived_iff
