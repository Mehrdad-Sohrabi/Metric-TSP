import Reservations.ProposalAncestor
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Certifying the full list without assuming any ancestor inequality
The nearest ancestor is selected from the same original region list.
The normalization by the probability of reaching a cell preserves
the two-side capacity needed at the ancestor.
-/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 4100000
set_option maxRecDepth 6800
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕄" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en
local notation "δ" => perRegion hc hx C ht en m a

structure LocalList (B : Listing 𝔇) : Prop where
  list : RegionList B.regions B.first B.second B.inner 𝕣
  active : ∀ P ∈ B.regions, 0 < δ P
  small : ∀ P ∈ B.regions, Grid.excess x P.P ≤ 0.24
  splits : ∀ P ∈ B.regions, (𝕄 P).NoSplit (edgeGraph (C.tree P))
  large : ∀ P ∈ B.regions, (𝕄 P).large = {B.left P,B.right P}
  witness : ∀ P ∈ B.regions, HeadTripod.Witness.shortfall (x:=x) P.P (fun A =>
    2 * amount 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P (𝕄 P).live (B.left P) (B.right P) A) (B.inner P)

theorem upgrade (ha : ∀ U ∈ (𝕃).removals, 0 ≤ a U) {B : Listing 𝔇}
    (H : LocalList hc hx C ht en m a B) : Certified hc hx C ht en m a B := by
  refine ⟨H.list,H.active,H.small,H.splits,H.large,H.witness,?_⟩
  intro P hP
  have he (Q : (𝔇).Region) (hQ : Q ∈ B.regions) : ex x Q.P ≤ 0.24 := by
    have hh := H.small Q hQ
    rw [Grid.excess,ite_eq_right (show Q.P ≠ univ from
      fun e => H.list.free Q hQ (e ▸ mem_univ _))] at hh
    exact hh
  have hh : B.parent P ∈ candidates B.regions B.inner P :=
    cap_mem B.regions B.inner P
  rcases mem_insert.mp hh with ht'|ht'
  · have hz : B.inner P \ B.parent P = ∅ := by rw [ht']; ext; simp
    rw [hz]
    simp only [pairSum,sum_empty,sum_const_zero]
    have h := H.list.witness P hP
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Admissible.cut_ge hx h.ne h.root))
  obtain ⟨Q,hQ,hB⟩ := mem_image.mp ht'
  obtain ⟨hQ,sub,meet⟩ := mem_filter.mp hQ
  have hne : B.left Q ≠ B.right Q := fun h => (H.list.poles Q hQ).2.2 (congrArg Q.kid h)
  obtain ⟨hu,hg,_⟩ := measured_pair 𝕟 C 𝕃 hc ht (T:=K₀) en m a Q (H.list.free Q hQ)
    (H.small Q hQ) ha (H.active Q hQ) (H.splits Q hQ) hne (H.large Q hQ)
  rw [← hB]
  exact selected_ancestor 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 Q (𝕄 Q).live (B.left Q) (B.right Q)
    (Bands.node_region P) P.upper.nonempty sub (H.list.witness P hP)
    (H.list.original P hP) (he P hP) meet (H.list.free Q hQ)
    (H.list.witness Q hQ) (H.list.original Q hQ) (H.witness Q hQ) hne (he Q hQ) hu hg

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.upgrade
