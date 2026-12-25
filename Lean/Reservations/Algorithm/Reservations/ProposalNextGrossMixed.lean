import Reservations.ProposalNextGrossGeometry
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Remaining charges from the gross list at mixed rates -/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 850000
set_option maxRecDepth 8300
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕀" => enlarged C 𝕃 en m
local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "𝔹" => gross_selectedList hc hx C ht en (𝕀) (𝕓)
local notation "𝕁" => gross_residual hc hx C ht en (𝕀) (𝕓) (𝔹)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "E" => Grid.excess x P.P
local notation "ℓ" => gross_lossAt hc hx C ht en (𝕀) (𝕓) P

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en) (ha : ∀ U ∈ ((provided (ProjectionBound.band c x s hs) hx)).removals, a U ∈ Set.Icc (0:ℝ) 1)
  (choices : ∀ U ∈ ((provided (ProjectionBound.band c x s hs) hx)).removals, Small.Survivor.Choice (Grid.excess x U) (a U))

include ok ha choices in
theorem gross_selected_payment (h : 0 < 𝕁 P) (on : P ∈ (𝔹).regions) :
    P.P ∈ (𝕃).removals ∧ Small.Survivor.assigned E (a P.P) ∧ 0 < ℓ ∧
      𝕁 P ≤ headCoeff * (1.26*ℓ) := by
  have ha' : ∀ U ∈ (𝕃).removals, 0 ≤ 𝕓 U :=
    fun U hU => (mixed_ok C 𝕃 en m a ok ha U hU).1
  have hm := gross_selected_removed hc hx C ht en (𝕀) (𝕓) P ha' h on
  obtain ⟨u,r,t,fail,hp,hl,hi,hnum⟩ :=
    gross_paid_geometry hc hx C ht en (𝕀) (𝕓) P ha' hm h on
  obtain ⟨he,_,hI⟩ := gross_removed_positive hc hx C ht en (𝕀) (𝕓) P h hm
  have inc := enlarged_income C 𝕃 en m (U:=P.P) (u:=u) hI he fail.2.2.2.1 hi
  change Small.Survivor.obstruction E u r
    (Small.Survivor.fraction E (a P.P) (m P.P) (𝕀 P.P)) at fail
  have q := Small.Survivor.fraction_price (m:=m P.P) (I:=𝕀 P.P)
    (b:=a P.P) (e:=E) (u:=u) (T:=r) (F:=Child.distribution E) (t:=t) (L:=ℓ)
    (choices P.P hm) (ha P.P hm).1 fail
    (enlarged_lo C 𝕃 en m ok hm) inc hp.le hl (F_le E)
  have price := hnum.trans (mul_le_mul_of_nonneg_left q head_nn)
  have pos := pos_of_mul_pos_right (h.trans_le price) head_nn
  by_cases h' : Small.Survivor.assigned E (a P.P)
  · rw [Small.Survivor.omitted,ite_eq_left h'] at price pos
    exact ⟨hm,h',pos_of_mul_pos_right pos (by norm_num),price⟩
  rw [Small.Survivor.omitted,ite_eq_right h'] at pos
  exact (lt_irrefl _ pos).elim

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.gross_selected_payment

namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 850000
set_option maxRecDepth 8300
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕀" => enlarged C 𝕃 en m
local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "𝔹" => gross_selectedList hc hx C ht en (𝕀) (𝕓)
local notation "𝕁" => gross_residual hc hx C ht en (𝕀) (𝕓) (𝔹)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "E" => Grid.excess x P.P
local notation "ℓ" => gross_lossAt hc hx C ht en (𝕀) (𝕓) P

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en) (ha : ∀ U ∈ ((provided (ProjectionBound.band c x s hs) hx)).removals, a U ∈ Set.Icc (0:ℝ) 1)
  (choices : ∀ U ∈ ((provided (ProjectionBound.band c x s hs) hx)).removals, Small.Survivor.Choice (Grid.excess x U) (a U))

include ok ha in
theorem gross_simple_free (on : P ∈ (𝔹).regions)
    (simple : Small.Survivor.Simple E (a P.P) (m P.P)) : 𝕁 P ≤ 0 := by
  by_contra! h
  have ha' : ∀ U ∈ (𝕃).removals, 0 ≤ 𝕓 U :=
    fun U hU => (mixed_ok C 𝕃 en m a ok ha U hU).1
  have hm := gross_selected_removed hc hx C ht en (𝕀) (𝕓) P ha' h on
  obtain ⟨u,r,t,fail,hp,_,hi,hnum⟩ :=
    gross_paid_geometry hc hx C ht en (𝕀) (𝕓) P ha' hm h on
  obtain ⟨he,_,hI⟩ := gross_removed_positive hc hx C ht en (𝕀) (𝕓) P h hm
  have inc := enlarged_income C 𝕃 en m (U:=P.P) (u:=u) hI he fail.2.2.2.1 hi
  change Small.Survivor.obstruction E u r
    (Small.Survivor.fraction E (a P.P) (m P.P) (𝕀 P.P)) at fail
  have q := Small.Survivor.simple_price (m:=m P.P) (I:=𝕀 P.P)
    (b:=a P.P) (e:=E) (u:=u) (T:=r) (F:=Child.distribution E) (t:=t) (L:=ℓ) simple (ha P.P hm).1 fail
    (enlarged_lo C 𝕃 en m ok hm) inc hp.le (F_le E)
  exact h.not_ge (hnum.trans (mul_nonpos_of_nonneg_of_nonpos head_nn q))

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.gross_simple_free

namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 850000
set_option maxRecDepth 8300
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕀" => enlarged C 𝕃 en m
local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "𝔹" => gross_selectedList hc hx C ht en (𝕀) (𝕓)
local notation "𝕁" => gross_residual hc hx C ht en (𝕀) (𝕓) (𝔹)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "E" => Grid.excess x P.P
local notation "ℓ" => gross_lossAt hc hx C ht en (𝕀) (𝕓) P

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en) (ha : ∀ U ∈ ((provided (ProjectionBound.band c x s hs) hx)).removals, a U ∈ Set.Icc (0:ℝ) 1)
  (choices : ∀ U ∈ ((provided (ProjectionBound.band c x s hs) hx)).removals, Small.Survivor.Choice (Grid.excess x U) (a U))

def gross_leakBill :=
  if P ∈ (𝔹).regions ∧ P.P ∈ (𝕃).removals ∧ Small.Survivor.assigned E (a P.P) ∧ 0 < ℓ ∧ 0 < 𝕁 P
    then headCoeff*(1.26*ℓ) else 0

def gross_openBill :=
  if P ∈ (𝔹).regions then 0 else 𝕁 P

include ok ha choices in
theorem gross_mixed_local :
    𝕁 P ≤ gross_openBill hc hx C ht en m a P + gross_leakBill hc hx C ht en m a P := by
  rw [gross_openBill,gross_leakBill]
  by_cases on : P ∈ (𝔹).regions
  · rw [ite_eq_left on,zero_add]
    rcases le_or_gt (𝕁 P) 0 with h|h
    · refine h.trans ?_
      split
      next h' => exact mul_nonneg head_nn (mul_nonneg (by norm_num) h'.2.2.2.1.le)
      exact le_rfl
    obtain ⟨hm,hb,hl,hp⟩ := gross_selected_payment hc hx C ht en m a P ok ha choices h on
    rw [ite_eq_left ⟨on,hm,hb,hl,h⟩]
    exact hp
  rw [ite_eq_right on,ite_eq_right (fun h => on h.1),add_zero]

def gross_sumHeads :=
  (∑ P : (𝔇).Region, P.price *
    (gross_openBill hc hx C ht en m a P + gross_leakBill hc hx C ht en m a P)) - (poleCost:ℝ)*precision

include ok ha choices in
theorem gross_mixed_remainder (hn2 : 2 ≤ n) (unit : lpCost c x = 1) :
    grossBalance hc hx C ht en (𝕀) (𝕓) (tourOpt c) ≤ gross_sumHeads hc hx C ht en m a := by
  have ha' : ∀ U ∈ (𝕃).removals, 0 ≤ 𝕓 U :=
    fun U hU => (mixed_ok C 𝕃 en m a ok ha U hU).1
  refine (gross_automatic_remainder hc hx C ht en (𝕀) (𝕓) hn2 unit ha').trans ?_
  exact sub_le_sub (sum_le_sum fun P _ => mul_le_mul_of_nonneg_left
    (gross_mixed_local hc hx C ht en m a P ok ha choices) ((𝔇).positive P.level).le) le_rfl

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.gross_mixed_remainder
