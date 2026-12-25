import Reservations.ProposalDiscount
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Pricing the measured small-cell proposal list
A certified list refers only to the underlying LP, the chosen directions
and the normalized incoming row data. Neither a tour estimate nor a
tree law is a field of the list. The explicit remainder retains unlisted
debts and clips each selected debt to its numerical shortfall.
-/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap Exchange Trees
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x}

structure Listing (d : Bands c x) where
  regions : Finset d.Region
  left : ∀ P : d.Region, Fin P.children.card
  right : ∀ P : d.Region, Fin P.children.card
  inner : d.Region → Piece (n+1)

namespace Listing
variable (B : Listing d)
def first (P : d.Region) := P.kid (B.left P)
def second (P : d.Region) := P.kid (B.right P)
def parent (P : d.Region) := cap B.regions B.inner P

def empty (d : Bands c x) : Listing d :=
  ⟨∅,fun P => ⟨0,by have := P.two_children; omega⟩,
    fun P => ⟨0,by have := P.two_children; omega⟩,fun _ => ∅⟩

theorem score_nn (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x)) (P : d.Region) :
    0 ≤ score hx μ B.regions B.first B.second B.inner P := by
  unfold score expected splitMean
  refine sum_nonneg fun T _ => mul_nonneg ((asLaw μ).nonneg _)
    (sum_nonneg fun i _ => mul_nonneg ((rootLaw hx).nonneg _)
    (sum_nonneg fun j _ => mul_nonneg ((rootLaw hx).nonneg _) ?_))
  dsimp only [realizedScore]
  split
  · exact le_max_left _ _
  exact le_rfl

end Listing
end Reservations.Exterior.Proposals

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

structure Certified (B : Listing 𝔇) : Prop where
  list : RegionList B.regions B.first B.second B.inner 𝕣
  active : ∀ P ∈ B.regions, 0 < δ P
  small : ∀ P ∈ B.regions, Grid.excess x P.P ≤ 0.24
  splits : ∀ P ∈ B.regions, (𝕄 P).NoSplit (edgeGraph (C.tree P))
  large : ∀ P ∈ B.regions, (𝕄 P).large = {B.left P,B.right P}
  witness : ∀ P ∈ B.regions, HeadTripod.Witness.shortfall (x:=x) P.P (fun A =>
    2 * amount 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P (𝕄 P).live (B.left P) (B.right P) A) (B.inner P)
  leak : ∀ P ∈ B.regions, pairSum x P.P (B.inner P \ B.parent P) ≤ 1.5*ex x (B.inner P)

theorem certified_empty : Certified hc hx C ht en m a (.empty 𝔇) := by
  constructor
  · constructor <;> intro P hP <;> exact (notMem_empty _ hP).elim
  all_goals intro P hP; exact (notMem_empty _ hP).elim

def residual (B : Listing 𝔇) (P : (𝔇).Region) :=
  if P ∈ B.regions then
    min (δ P) (unpaid 𝕟 C 𝕃 hc ht (T:=K₀) en a P (B.left P) (B.right P) (B.inner P) (B.parent P))
  else δ P

theorem residual_le (B : Listing 𝔇) (P : (𝔇).Region) :
    residual hc hx C ht en m a B P ≤ δ P := by
  rw [residual]
  split
  · exact min_le_left _ _
  exact le_rfl

theorem proposal_remainder (hn2 : 2 ≤ n) (unit : lpCost c x = 1)
    (ha : ∀ U ∈ (𝕃).removals, 0 ≤ a U) {B : Listing 𝔇}
    (H : Certified hc hx C ht en m a B) :
    activationBalance hc hx C ht en m a (tourOpt c) ≤
      (∑ P : (𝔇).Region, P.price * residual hc hx C ht en m a B P) -
        (poleCost:ℝ)*precision := by
  obtain ⟨μ,hμ,_⟩ := exterior_events hn2 hx
  refine local_balance hc hx C ht en m a hn2 unit H.list μ _ ?_ ?_
  · intro P hP
    rw [residual,ite_eq_left hP,add_min]
    have hK : 0 ≤ (K:ℝ) := by exact_mod_cast (show (0:ℚ) ≤ K by decide +kernel)
    refine le_min (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hK head_nn)
      (B.score_nn hx μ P))) ?_
    have hne : B.left P ≠ B.right P :=
      fun h => (H.list.poles P hP).2.2 (congrArg P.kid h)
    obtain ⟨sub,mem⟩ := below_cap B.regions B.inner P (cap_mem B.regions B.inner P)
    exact small_price 𝕟 C 𝕃 hc ht (T:=K₀) en m a P μ hμ (H.list.free P hP)
      (H.small P hP) ha (H.active P hP) (H.splits P hP) hne (H.large P hP)
      (H.list.witness P hP) (H.list.original P hP) (H.witness P hP) mem sub (H.leak P hP)
  intro P hP
  rw [residual,ite_eq_right hP]

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.proposal_remainder
