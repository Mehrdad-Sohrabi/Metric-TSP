import Reservations.WallLowPrice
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
local notation "F" => Child.distribution E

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
local notation "Pay" => Laminar.HeadSite.Access.charge (P.P ∈ Bands.Schedules.removals 𝕃) E (𝕓 P.P)

/-- A common input for the original advertised pairs and the pairs seen
only when a wall is discarded. Different cells may use different live rows. -/
structure Bid (b : ℝ) (v w : Fin P.children.card) (I : Piece (n+1))
    (S : Finset (HeadTripod.Rows C)) : Prop where
  free : 𝕣 ∉ P.P
  small : E ≤ 0.24
  tiny : P.P ∉ (𝕃).removals → E < 0.093
  distinct : v ≠ w
  side : Admissible.Side x P.P 𝕣 I
  original : ∀ A ∈ (𝔇).nodes, Disjoint A P.P → A ⊆ I ∨ A ⊆ (P.P ∪ I)ᶜ
  short : HeadTripod.Witness.shortfall (x:=x) P.P
    (fun A => 2 * amount 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P S v w A) I
  upper : 𝕦 S v w ≤ 1/2
  uncovered : 0 < 𝕥 (P.kid v) (P.kid w) (𝕦 S v w)
  income : P.P ∈ (𝕃).removals →
    2 * 𝕦 S v w + E ≤ 𝕀 P.P
  price : b ≤ headCoeff * Pay (𝕥 (P.kid v) (P.kid w) (𝕦 S v w))

variable (other : RetRule (n+1))
local notation "Rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 Enabled other Picked
local notation "Keep" => procKeep x 𝕣 Rule
local notation "Cut" => absentSecond hc hx C ht en P
local notation "Request" => Bid hc hx C ht en m a P

/-- The deducted amount is on the signed, per-price scale. A cell makes
at most one proposal even if many thresholds discard it. -/
def Earns (b : ℝ) : Prop := 0 < Bill ∧ E ≤ (Column.y:ℝ) ∧ 0 < regionBalance hc hx C ht en m a P ∧
    ∃ z, ¬Keep z P.P ∧ b ≤ Bill - headCoeff * (F * Cut (Keep z))

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en)
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)

include ok ha

theorem old_bid (on : P ∈ (Old).regions) :
    Request δ ((Old).left P) ((Old).right P) ((Old).inner P) (D).live := by
  have nn : ∀ U ∈ (𝕃).removals, 0 ≤ 𝕓 U := fun U hU =>
    (mixed_ok C 𝕃 en m a ok ha U hU).1
  have H := gross_automatic hc hx C ht en (𝕀) (𝕓) nn
  have hr := H.list.free P on
  have he := H.small P on
  have ne : (Old).left P ≠ (Old).right P :=
    fun h => (H.list.poles P on).2.2 (congrArg P.kid h)
  obtain ⟨hu,hg,price⟩ := gross_measured_pair 𝕟 C 𝕃 hc ht (T:=K₀) en (𝕀) (𝕓) P hr he nn
    (H.active P on) (H.splits P on) ne (H.large P on)
  refine ⟨hr,he,?_,ne,H.list.witness P on,H.list.original P on,H.witness P on,hu,hg,?_,price⟩
  · intro hm
    have h := H.active P on
    rw [gross_perRegion,gross_freeDebt,ite_eq_right (not_or_intro hr hm),
      activeDebt,ite_eq_right (fun h => hm h.1),add_zero] at h
    have no := H.splits P on
    rw [actual,ite_eq_right hm] at no
    exact ((gross_gap_categories 𝕟 C 𝕃 hc ht (T:=K₀) P
      ⟨hr,hm,he.trans (by norm_num [Column.y])⟩ h).2 no).1
  intro hm
  have inc : 0 < 𝕀 P.P := by
    have h := H.active P on
    have pos : 0 < claim x (𝕀) (𝕓) P.P := by
      by_contra ng
      simp only [gross_perRegion,gross_freeDebt,hm,or_true,ite_true,activeDebt,ng,and_false,
        ite_false,add_zero] at h
      exact lt_irrefl _ h
    rw [claim,gain,ite_eq_left he] at pos
    by_contra! nonpos
    have le := nonpos.trans (mul_nonneg (by norm_num [Column.phi] : 0 ≤ 3 + (Column.phi:ℝ))
      (parent_excess_nn P hx))
    rw [max_eq_left (sub_nonpos.mpr le),mul_zero] at pos
    exact lt_irrefl _ pos
  apply enlarged_income C 𝕃 en m inc he hu
  have lim : (∑ i ∈ (D).live, (D).mass i) ≤ Laminar.HeadSite.Access.support C 𝕃 𝕣 en P.P := by
    rw [actual,ite_eq_left hm]
    exact Laminar.HeadSite.Access.restricted_mass 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 en P hm
  rw [actual_width 𝕟 C 𝕃 hc ht en P hr]
  exact (D).width_income ne (by rw [H.large P on]; ext; simp) lim

theorem new_bid {b : ℝ} (pos : 0 < b) (h : Earns hc hx C ht en m a P other b) :
    ∃ v w I S, Request b v w I S := by
  obtain ⟨due,he,liveDebt,z,hd,big⟩ := h
  have nr := (discarded hc hx C ht en m a P other z ok ha due liveDebt he hd).1
  obtain ⟨v,w,I,L⟩ := live_proposal hc hx C ht en m a P other z ok ha due liveDebt he hd
    (sub_pos.mp (pos.trans_le big))
  refine ⟨v,w,I,(liveCell hc hx C ht en P (Keep z)).live,L.free,L.small.le.trans (by norm_num),
    fun _ => L.small,L.distinct,L.admissible.1,?_,L.short,L.upper,L.uncovered,
    fun h => (nr h).elim,?_⟩
  · intro A hA apart
    refine L.admissible.2.2 A ?_ apart
    by_cases top : A = univ
    · exact (mem_ofBands 𝔇 𝕟).mpr (.inr (.inl top))
    exact (mem_ofBands 𝔇 𝕟).mpr (.inl (Bands.node_level hA top))
  rw [Laminar.HeadSite.Access.charge,ite_eq_right nr]
  exact big.trans L.charge

theorem bid_exists {b : ℝ} (earn : 0 < b → Earns hc hx C ht en m a P other b)
    (on : P ∈ (Old).regions ∨ 0 < b) :
    ∃ v w I S, Request (δ - (Gross - b)) v w I S := by
  by_cases prev : P ∈ (Old).regions
  · have hb : b ≤ 0 := le_of_not_gt fun h =>
      (open_data hc hx C ht en m a P (earn h).1).1 prev
    have B := old_bid hc hx C ht en m a P ok ha prev
    refine ⟨(Old).left P,(Old).right P,(Old).inner P,(D).live,{ B with price := le_trans ?_ B.price }⟩
    rw [gross_openBill,ite_eq_left prev]
    exact sub_le_self _ (sub_nonneg.mpr hb)
  have pos := on.resolve_left prev
  rw [gross_openBill,ite_eq_right prev,gross_residual,ite_eq_right prev,sub_sub_cancel]
  exact new_bid hc hx C ht en m a P other ok ha pos (earn pos)

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.bid_exists
