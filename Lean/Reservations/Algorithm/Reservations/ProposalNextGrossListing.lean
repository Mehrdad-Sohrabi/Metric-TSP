import Reservations.ProposalNextGrossSmall
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Automatic witness selection before spending child credits -/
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
local notation "δ" => gross_perRegion hc hx C ht en m a

structure gross_Certified (B : Listing 𝔇) : Prop where
  list : RegionList B.regions B.first B.second B.inner 𝕣
  active : ∀ P ∈ B.regions, 0 < δ P
  small : ∀ P ∈ B.regions, Grid.excess x P.P ≤ 0.24
  splits : ∀ P ∈ B.regions, (𝕄 P).NoSplit (edgeGraph (C.tree P))
  large : ∀ P ∈ B.regions, (𝕄 P).large = {B.left P,B.right P}
  witness : ∀ P ∈ B.regions, HeadTripod.Witness.shortfall (x:=x) P.P (fun A =>
    2 * amount 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P (𝕄 P).live (B.left P) (B.right P) A) (B.inner P)
  leak : ∀ P ∈ B.regions, pairSum x P.P (B.inner P \ B.parent P) ≤ 1.5*ex x (B.inner P)

def gross_residual (B : Listing 𝔇) (P : (𝔇).Region) :=
  if P ∈ B.regions then
    min (δ P) (unpaid 𝕟 C 𝕃 hc ht (T:=K₀) en a P (B.left P) (B.right P) (B.inner P) (B.parent P))
  else δ P

theorem gross_residual_le (B : Listing 𝔇) (P : (𝔇).Region) :
    gross_residual hc hx C ht en m a B P ≤ δ P := by
  rw [gross_residual]
  split
  · exact min_le_left _ _
  exact le_rfl

theorem gross_proposal_remainder (hn2 : 2 ≤ n) (unit : lpCost c x = 1)
    (ha : ∀ U ∈ (𝕃).removals, 0 ≤ a U) {B : Listing 𝔇}
    (H : gross_Certified hc hx C ht en m a B) :
    grossBalance hc hx C ht en m a (tourOpt c) ≤
      (∑ P : (𝔇).Region, P.price * gross_residual hc hx C ht en m a B P) -
        (poleCost:ℝ)*precision := by
  obtain ⟨μ,hμ,_⟩ := exterior_events hn2 hx
  refine gross_local_balance hc hx C ht en m a hn2 unit H.list μ _ ?_ ?_
  · intro P hP
    rw [gross_residual,ite_eq_left hP,add_min]
    have hK : 0 ≤ (K:ℝ) := by exact_mod_cast (show (0:ℚ) ≤ K by decide +kernel)
    refine le_min (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hK head_nn)
      (B.score_nn hx μ P))) ?_
    have hne : B.left P ≠ B.right P :=
      fun h => (H.list.poles P hP).2.2 (congrArg P.kid h)
    obtain ⟨sub,mem⟩ := below_cap B.regions B.inner P (cap_mem B.regions B.inner P)
    exact gross_small_price 𝕟 C 𝕃 hc ht (T:=K₀) en m a P μ hμ (H.list.free P hP)
      (H.small P hP) ha (H.active P hP) (H.splits P hP) hne (H.large P hP)
      (H.list.witness P hP) (H.list.original P hP) (H.witness P hP) mem sub (H.leak P hP)
  intro P hP
  rw [gross_residual,ite_eq_right hP]

structure gross_LocalList (B : Listing 𝔇) : Prop where
  list : RegionList B.regions B.first B.second B.inner 𝕣
  active : ∀ P ∈ B.regions, 0 < δ P
  small : ∀ P ∈ B.regions, Grid.excess x P.P ≤ 0.24
  splits : ∀ P ∈ B.regions, (𝕄 P).NoSplit (edgeGraph (C.tree P))
  large : ∀ P ∈ B.regions, (𝕄 P).large = {B.left P,B.right P}
  witness : ∀ P ∈ B.regions, HeadTripod.Witness.shortfall (x:=x) P.P (fun A =>
    2 * amount 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P (𝕄 P).live (B.left P) (B.right P) A) (B.inner P)

theorem gross_upgrade (ha : ∀ U ∈ (𝕃).removals, 0 ≤ a U) {B : Listing 𝔇}
    (H : gross_LocalList hc hx C ht en m a B) : gross_Certified hc hx C ht en m a B := by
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
  obtain ⟨hu,hg,_⟩ := gross_measured_pair 𝕟 C 𝕃 hc ht (T:=K₀) en m a Q (H.list.free Q hQ)
    (H.small Q hQ) ha (H.active Q hQ) (H.splits Q hQ) hne (H.large Q hQ)
  rw [← hB]
  exact selected_ancestor 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 Q (𝕄 Q).live (B.left Q) (B.right Q)
    (Bands.node_region P) P.upper.nonempty sub (H.list.witness P hP)
    (H.list.original P hP) (he P hP) meet (H.list.free Q hQ)
    (H.list.witness Q hQ) (H.list.original Q hQ) (H.witness Q hQ) hne (he Q hQ) hu hg

def gross_CanPropose (P : (𝔇).Region) : Prop :=
  0 < δ P ∧ 𝕣 ∉ P.P ∧ Grid.excess x P.P ≤ 0.24 ∧
    (𝕄 P).NoSplit (edgeGraph (C.tree P)) ∧ ∃ v w I, Fits hc hx C ht en P v w I

theorem gross_picks (P : (𝔇).Region) :
    ∃ v w I, gross_CanPropose hc hx C ht en m a P → Fits hc hx C ht en P v w I := by
  by_cases h : gross_CanPropose hc hx C ht en m a P
  · obtain ⟨v,w,I,hh⟩ := h.2.2.2.2
    exact ⟨v,w,I,fun _ => hh⟩
  have h₀ := P.two_children
  exact ⟨⟨0,by omega⟩,⟨0,by omega⟩,∅,fun h' => (h h').elim⟩

theorem gross_selected_exists :
    ∃ B : Listing 𝔇, B.regions = univ.filter (gross_CanPropose hc hx C ht en m a) ∧
      gross_LocalList hc hx C ht en m a B := by
  choose v w I chooseSpec using gross_picks hc hx C ht en m a
  let B : Listing 𝔇 := ⟨univ.filter (gross_CanPropose hc hx C ht en m a),v,w,I⟩
  have active (P) (hP : P ∈ B.regions) : gross_CanPropose hc hx C ht en m a P :=
    (mem_filter.mp hP).2
  have choice (P) (hP : P ∈ B.regions) := chooseSpec P (active P hP)
  refine ⟨B,rfl,⟨?_,fun P hP => (active P hP).1,fun P hP => (active P hP).2.2.1,
    fun P hP => (active P hP).2.2.2.1,fun P hP => (choice P hP).2.1,
    fun P hP => (choice P hP).2.2.2.2⟩⟩
  refine ⟨fun P hP => (active P hP).2.1,?_,fun P hP => (choice P hP).2.2.1,
    fun P hP => (choice P hP).2.2.2.1⟩
  intro P hP
  exact ⟨P.kid_mem _,P.kid_mem _,fun he => (choice P hP).1 (P.kid_inj he)⟩

def gross_selectedList := (gross_selected_exists hc hx C ht en m a).choose

theorem gross_selected_iff (P : (𝔇).Region) :
    P ∈ (gross_selectedList hc hx C ht en m a).regions ↔ gross_CanPropose hc hx C ht en m a P := by
  rw [gross_selectedList,(gross_selected_exists hc hx C ht en m a).choose_spec.1]
  simp only [mem_filter,mem_univ,true_and]

theorem gross_automatic (ha : ∀ U ∈ (𝕃).removals, 0 ≤ a U) :
    gross_Certified hc hx C ht en m a (gross_selectedList hc hx C ht en m a) :=
  gross_upgrade hc hx C ht en m a ha (gross_selected_exists hc hx C ht en m a).choose_spec.2

def gross_measuredRemainder :=
  (∑ P : (𝔇).Region, P.price * gross_residual hc hx C ht en m a (gross_selectedList hc hx C ht en m a) P)
    - (poleCost:ℝ)*precision

theorem gross_automatic_remainder (hn2 : 2 ≤ n) (unit : lpCost c x = 1)
    (ha : ∀ U ∈ (𝕃).removals, 0 ≤ a U) :
    grossBalance hc hx C ht en m a (tourOpt c) ≤ gross_measuredRemainder hc hx C ht en m a :=
  gross_proposal_remainder hc hx C ht en m a hn2 unit ha (gross_automatic hc hx C ht en m a ha)

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.gross_automatic_remainder
