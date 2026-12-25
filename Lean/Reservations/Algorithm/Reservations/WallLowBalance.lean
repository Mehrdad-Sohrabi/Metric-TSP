import Reservations.WallLowCover
import Reservations.RegionalCreditBalance
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Review.Initial.Access.LowWalls
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Laminar.HeadT1 Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 4500000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge 𝔇 hx
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)

local notation "𝕀" => enlarged C 𝕃 en m
local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "Old" => gross_selectedList hc hx C ht en (𝕀) (𝕓)
local notation "δ" => gross_perRegion hc hx C ht en (𝕀) (𝕓)
local notation "Gross" => gross_openBill hc hx C ht en m a

local notation "𝕐" => rateMap (L:=𝕃) (leakAllowance hx 𝕃 m a)

theorem cap_arrival :
    (∑ P : (𝔇).Region, P.price * leakCap hx m a P) ≤
      ∑ U ∈ members c ∩ (𝕃).removals, arrival hc (𝔇).u U * ((gamma:ℝ)*𝕐 U) := by
  let f (U : Piece (n+1)) := if U ∈ (𝕃).removals then headCoeff*𝕐 U else 0
  have hu : univ ∉ (𝕃).removals := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (member_info (child_info hc _ ((𝕃).removal_parent i hi)).1).2 rfl
  have hb : (∑ U ∈ members c ∩ (𝕃).removals, birth hc (𝔇).u U * (headCoeff*𝕐 U)) =
      ∑ P : (𝔇).Region, P.price * f P.P := by
    rw [← sum_birth hc (𝔇) f (by simp [f,hu]),← filter_mem_eq_inter,sum_filter]
    exact sum_congr rfl fun U _ => by simp only [f,mul_ite,mul_zero]
  change (∑ P : (𝔇).Region, P.price * f P.P) ≤ _
  rw [← hb]
  refine sum_le_sum fun U hU => ?_
  obtain ⟨hu,hm⟩ := mem_inter.mp hU
  have hk := (prices_nn hc (shift_ok (𝔇)) hu).2.2.1
  have hp : 0 < (rho:ℝ) := by norm_num [rho]
  have hl : (mu:ℝ)*birth hc (𝔇).u U ≤ arrival hc (𝔇).u U :=
    sub_nonneg.mp (by simpa only [zero_mul] using ((le_div_iff₀ hp).mp hk))
  have hh := mul_le_mul_of_nonneg_right hl (mul_nonneg gamma_nn (leak_allow_nn hx m a hm))
  unfold headCoeff
  linarith only [hh]

theorem cap_sites :
    (∑ P : (𝔇).Region, P.price * leakCap hx m a P) +
      changeTotal hc hx C en m a ≤ siteAdjustments hx C en m a := by
  refine (add_le_add (cap_arrival hc hx m a)
    (le_refl (changeTotal hc hx C en m a))).trans ?_
  rw [changeTotal,← sum_add_distrib]
  simp_rw [← mul_add]
  rw [(𝕃).sum_removed hc,siteAdjustments,atSites]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [rateMap_eq _ i (U:=(𝕃).U i) (mem_insert_self _ _),
      rateMap_eq _ i (U:=(𝕃).V i) (mem_insert_of_mem (mem_singleton_self _))]
  rfl

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en)
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (choices : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals,
      Small.Survivor.Choice (Grid.excess x U) (a U))

variable (other : RetRule (n+1)) (bonus : (ProjectionBound.band c x s hs).Region → ℝ)
local notation "Cost" => fun P => δ P - (Gross P - bonus P)
local notation "Due" => fun P => Gross P - bonus P + leakCap hx m a P

/-- The ancestor estimate is valid for *any* mixture of row sets. -/
theorem bid_ancestor (B : Listing 𝔇)
    (rows : (𝔇).Region → Finset (HeadTripod.Rows C))
    (H : ∀ P ∈ B.regions, Bid hc hx C ht en m a P ((Cost) P)
      (B.left P) (B.right P) (B.inner P) (rows P)) (P) (hP : P ∈ B.regions) :
    pairSum x P.P (B.inner P \ B.parent P) ≤ 1.5*ex x (B.inner P) := by
  have small (Q : (𝔇).Region) (hQ : Q ∈ B.regions) : ex x Q.P ≤ 0.24 := by
    have hh := (H Q hQ).small
    rw [Grid.excess,ite_eq_right (show Q.P ≠ univ from
      fun e => (H Q hQ).free (e ▸ mem_univ _))] at hh
    exact hh
  have top : B.parent P ∈ candidates B.regions B.inner P := cap_mem B.regions B.inner P
  rcases mem_insert.mp top with up|up
  · have empty : B.inner P \ B.parent P = ∅ := by rw [up]; ext; simp
    rw [empty]
    simp only [pairSum,sum_empty,sum_const_zero]
    have hi := (H P hP).side
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Admissible.cut_ge hx hi.ne hi.root))
  obtain ⟨Q,hQ,hB⟩ := mem_image.mp up
  obtain ⟨hQ,sub,meet⟩ := mem_filter.mp hQ
  rw [← hB]
  exact selected_ancestor 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 Q (rows Q) (B.left Q) (B.right Q)
    (Bands.node_region P) P.upper.nonempty sub (H P hP).side (H P hP).original (small P hP)
    meet (H Q hQ).free (H Q hQ).side (H Q hQ).original (H Q hQ).short (H Q hQ).distinct
    (small Q hQ) (H Q hQ).upper (H Q hQ).uncovered

include ok ha choices

/-- The actual tour discount is used once, on the combined list.
Changing the list also changes the ancestor of an old proposal. -/
theorem combined_balance (hn2 : 2 ≤ n) (unit : lpCost c x = 1)
    (earn : ∀ P, 0 < bonus P → Earns hc hx C ht en m a P other (bonus P)) :
    grossBalance hc hx C ht en (𝕀) (𝕓) (tourOpt c) ≤
      (∑ P : (𝔇).Region, P.price * ((Due) P)) - (poleCost:ℝ)*precision := by
  let active (P : (𝔇).Region) := P ∈ (Old).regions ∨ 0 < bonus P
  have pick (P : (𝔇).Region) :
      ∃ v w I S, active P → Bid hc hx C ht en m a P ((Cost) P) v w I S := by
    by_cases on : active P
    · obtain ⟨v,w,I,S,h⟩ := bid_exists hc hx C ht en m a P other ok ha (earn P) on
      exact ⟨v,w,I,S,fun _ => h⟩
    have := P.two_children
    exact ⟨⟨0,by omega⟩,⟨0,by omega⟩,∅,∅,fun h => (on h).elim⟩
  choose v w I rows good using pick
  let B : Listing 𝔇 := ⟨univ.filter active,v,w,I⟩
  have H (P) (hP : P ∈ B.regions) : Bid hc hx C ht en m a P ((Cost) P)
      (B.left P) (B.right P) (B.inner P) (rows P) := good P (mem_filter.mp hP).2
  have list : RegionList B.regions B.first B.second B.inner 𝕣 := by
    refine ⟨fun P h => (H P h).free,?_,fun P h => (H P h).side,fun P h => (H P h).original⟩
    intro P h
    exact ⟨P.kid_mem _,P.kid_mem _,fun eq => (H P h).distinct (P.kid_inj eq)⟩
  obtain ⟨μ,hμ,_⟩ := exterior_events hn2 hx
  refine gross_local_balance hc hx C ht en (𝕀) (𝕓) hn2 unit list μ (Due) ?_ ?_
  · intro P hP
    have leak := bid_ancestor hc hx C ht en m a bonus B rows H P hP
    have paid := bid_price hc hx C ht en m a P ok ha choices B (H P hP) leak μ hμ
    linarith only [paid]
  intro P hP
  have off : ¬active P := fun h => hP (mem_filter.mpr ⟨mem_univ _,h⟩)
  have prev : P ∉ (Old).regions := fun h => off (.inl h)
  have hb : bonus P ≤ 0 := le_of_not_gt fun h => off (.inr h)
  change δ P ≤ Gross P - bonus P + leakCap hx m a P
  rw [gross_openBill,ite_eq_right prev,gross_residual,ite_eq_right prev]
  linarith only [hb,leakCap_nn hx m a P]

/-- The change of parent can increase the recorded leak of an activated
member. Its site allowance, already reserved, covers that increase. -/
theorem bid_saving (hn2 : 2 ≤ n) (unit : lpCost c x = 1)
    (earn : ∀ P, 0 < bonus P → Earns hc hx C ht en m a P other (bonus P)) :
    (∑ P : (𝔇).Region, P.price * bonus P) ≤
      gross_openTotal hc hx C ht en m a + siteAdjustments hx C en m a -
        changeTotal hc hx C en m a - grossBalance hc hx C ht en (𝕀) (𝕓) (tourOpt c) := by
  have prices := combined_balance hc hx C ht en m a ok ha choices other bonus hn2 unit earn
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at prices
  rw [gross_openTotal]
  linarith only [prices,cap_sites hc hx C en m a]

/-- Every other signed regional balance is unchanged, including the
actual child returns, purchase debits and credits from negative regions. -/
theorem regional_bid_balance (hn2 : 2 ≤ n) (unit : lpCost c x = 1)
    (earn : ∀ P, 0 < bonus P → Earns hc hx C ht en m a P other (bonus P)) :
    grossBalance hc hx C ht en (𝕀) (𝕓) (tourOpt c) + changeTotal hc hx C en m a -
      grossSavings (c:=c) (s:=s) (hs:=hs) hx - (∑ P, fundedAt hc hx C ht en m a P) ≤
    siteAdjustments hx C en m a + (∑ P, regionBalance hc hx C ht en m a P) -
      firstReturns hc (𝔇) (childReturn 𝕃) - (poleCost:ℝ)*precision -
      (∑ P : (𝔇).Region, P.price * bonus P) := by
  have savings := bid_saving hc hx C ht en m a ok ha choices other bonus hn2 unit earn
  linarith only [savings,balance_sum hc hx C ht en m a]

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.regional_bid_balance
