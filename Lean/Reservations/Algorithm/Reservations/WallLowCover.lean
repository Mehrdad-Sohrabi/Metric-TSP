import Reservations.WallLowBid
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
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "D" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en P
local notation "E" => Grid.excess x P.P
local notation "G" => edgeGraph (C.tree P)

local notation "𝕀" => enlarged C 𝕃 en m
local notation "Bill" => jointOpenBill hc hx C ht en m a P
local notation "Enabled" => enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)
local notation "Picked" => pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)


local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "Old" => gross_selectedList hc hx C ht en (𝕀) (𝕓)
local notation "δ" => gross_perRegion hc hx C ht en (𝕀) (𝕓) P
local notation "Gross" => gross_openBill hc hx C ht en m a P
local notation "𝕦" => Laminar.HeadSite.Access.width 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P
local notation "𝕥" => Small.uncovered x P.P

local notation "Rate" => rateMap (L:=𝕃) (leakAllowance hx 𝕃 m a)

/-- Same allowance as the original site budget, independent of which
ancestor in the enlarged list meets the selected inner set first. -/
def leakCap := if P.P ∈ (𝕃).removals then headCoeff * Rate P.P else 0

theorem leakCap_nn : 0 ≤ leakCap hx m a P := by
  rw [leakCap]
  split
  · rename_i hm
    exact mul_nonneg head_nn (leak_allow_nn hx m a hm)
  exact le_rfl

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en)
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (choices : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals,
      Small.Survivor.Choice (Grid.excess x U) (a U))
variable (B : Listing (ProjectionBound.band c x s hs))
local notation "I" => B.inner P
local notation "A" => B.parent P
local notation "V" => P.kid (B.left P)
local notation "W" => P.kid (B.right P)
local notation "ℓ" => pairSum x P.P (I \ A)
local notation "𝕋" => Small.reserve x P.P V W
variable {b : ℝ} {S : Finset (HeadTripod.Rows C)}
local notation "u₀" => 𝕦 S (B.left P) (B.right P)
local notation "t₀" => 𝕥 V W u₀
local notation "Need" =>
  headCoeff * numeric (P.P ∈ Bands.Schedules.removals 𝕃) E (𝕓 P.P) u₀ 𝕋 ℓ t₀

include ok ha choices

/-- Recompute the possible leak after changing the simultaneous listing.
Survivors have zero unpaid amount by the verified benchmark table. -/
theorem bid_numeric (H : Bid hc hx C ht en m a P b (B.left P) (B.right P) I S)
    (leak : ℓ ≤ 1.5 * ex x I) :
    Need ≤ leakCap hx m a P := by
  rcases le_or_gt Need 0 with h|positive
  · exact h.trans (leakCap_nn hx m a P)
  have eq : ex x P.P = E := by
    rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun h => H.free (h ▸ mem_univ _))]
    rfl
  have hn := parent_excess_nn P hx
  have hu := H.upper
  have hp := H.uncovered
  have reserve : 0 ≤ 𝕋 := add_nonneg (le_max_left _ _) (le_max_left _ _)
  have fees : 0 ≤ Small.fees x P.P V W := by
    have h₀ := actual_target 𝕟 C 𝕃 hc ht (T:=K₀) en P H.free (B.left P) (B.right P)
    have h₁ : (D).topDef (B.left P) + (D).topDef (B.right P) = 𝕋 := by
      unfold actual
      split <;> rfl
    rw [HeadTripod.Cell.target,h₁] at h₀
    rw [← add_left_cancel h₀]
    exact add_nonneg (HeadTripod.poleFee_nn P hx _) (HeadTripod.poleFee_nn P hx _)
  have ht' : t₀ ≤ u₀ - 𝕋 - E := by
    rw [Small.uncovered,eq]
    linarith only [fees]
  have hl : 0 ≤ ℓ := by
    have h := Admissible.pair_mono hx P.P (empty_subset (I \ A))
    simpa only [pairSum,sum_empty,sum_const_zero] using h
  have g : Small.Cell x 𝕣 P.P I V W :=
    ⟨H.free,H.side,eq.le.trans H.small,(P.mem_children.mp (P.kid_mem (B.left P))).2,
      (P.mem_children.mp (P.kid_mem (B.right P))).2,
      (P.mem_children.mp (P.kid_mem (B.left P))).1.nonempty,
      (P.mem_children.mp (P.kid_mem (B.right P))).1.nonempty,
      HeadTripod.child_separation P _ _ H.distinct⟩
  have hl' : ℓ ≤ 1.5 * E := leak.trans (by linarith only [g.witness,g.j0 hx,eq])
  have tests := chart_tests hn H.small (fun hm => (mixed_ok C 𝕃 en m a ok ha P.P hm).1)
    hp (by linarith only [ht',hu,reserve]) positive
  by_cases hm : P.P ∈ (𝕃).removals
  · rw [Laminar.HeadSite.Access.multiplier,ite_eq_left hm] at tests
    have fail : Small.Survivor.obstruction E u₀ 𝕋
        (Small.Survivor.fraction E (a P.P) (m P.P) (𝕀 P.P)) :=
      ⟨hn,H.small,by linarith only [reserve,hp,ht'],hu,reserve,
        by linarith only [hp,ht'],tests.1⟩
    rw [numeric,Laminar.HeadSite.Access.charge,ite_eq_left hm,payment_equiv,
      leakCap,ite_eq_left hm]
    refine mul_le_mul_of_nonneg_left ?_ head_nn
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
    rw [rateMap_eq _ i hi,leakAllowance]
    split
    · rename_i simple
      exact Small.Survivor.simple_price simple (ha _ hm).1 fail
        (enlarged_lo C 𝕃 en m ok hm) (H.income hm) hp.le (F_le E)
    refine (Small.Survivor.fraction_price (L:=ℓ) (F:=Child.distribution E) (choices _ hm)
      (ha _ hm).1 fail (enlarged_lo C 𝕃 en m ok hm) (H.income hm) hp.le hl (F_le E)).trans ?_
    have le := le_min (show ℓ ≤ 0.36 by linarith only [hl',H.small])
      (B.outside_le P _ hx ((𝕃).removal_parent i hi))
    rw [Small.Survivor.omitted]
    split
    · exact mul_le_mul_of_nonneg_left le (by norm_num)
    exact mul_nonneg (by norm_num) (hl.trans le)
  rw [Laminar.HeadSite.Access.multiplier,ite_eq_right hm] at tests
  exact (no_surviving_chart (H.tiny hm) ⟨u₀,𝕋,t₀,ℓ,hn,H.small,
    by linarith only [reserve,hp,ht'],hu,reserve,by linarith only [hp,ht'],hp,ht',hl,hl',tests⟩).elim

theorem bid_price (H : Bid hc hx C ht en m a P b (B.left P) (B.right P) I S)
    (leak : ℓ ≤ 1.5 * ex x I) (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ) :
    b ≤ (K:ℝ)*headCoeff * score hx μ B.regions B.first B.second B.inner P +
      leakCap hx m a P := by
  have eq : ex x P.P = E := by
    rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun h => H.free (h ▸ mem_univ _))]
    rfl
  have g : Small.Cell x 𝕣 P.P I V W :=
    ⟨H.free,H.side,eq.le.trans H.small,(P.mem_children.mp (P.kid_mem (B.left P))).2,
      (P.mem_children.mp (P.kid_mem (B.right P))).2,
      (P.mem_children.mp (P.kid_mem (B.left P))).1.nonempty,
      (P.mem_children.mp (P.kid_mem (B.right P))).1.nonempty,
      HeadTripod.child_separation P _ _ H.distinct⟩
  obtain ⟨sub,mem⟩ := below_cap B.regions B.inner P (cap_mem B.regions B.inner P)
  have wit := exposure 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P S (B.left P) (B.right P)
    H.distinct H.side H.original H.short mem sub leak H.upper H.uncovered
  have hg := Small.guaranteed_bound hx μ hμ g wit
  rw [eq] at hg
  have hm := mul_le_mul_of_nonneg_left hg (by norm_num [K] : 0 ≤ (K:ℝ))
  refine H.price.trans (le_trans ?_ (add_le_add le_rfl
    (bid_numeric hc hx C ht en m a P ok ha choices B H leak)))
  rw [numeric,mul_comm (K:ℝ),mul_assoc headCoeff (K:ℝ),← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_iff_le_add'.mp (le_max_right _ _)).trans (add_le_add hm le_rfl)) head_nn

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.bid_price
