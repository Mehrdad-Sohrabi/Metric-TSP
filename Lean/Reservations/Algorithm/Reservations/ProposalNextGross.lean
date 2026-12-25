import Reservations.ProposalNextLedger
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Charging the full cell before transferring local child savings

Every cell first returns the savings of its surviving children. This avoids
losing a child's credit when its parent is already affordable.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadTripod HeadT1
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 6200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (P : d.Region)
local notation "𝕣" => Fin.last n
local notation "𝕄" => site_lossCell hn C L hc hK (T := T) 𝕣 P
local notation "E" => Grid.excess x P.P
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "Δ" => siteDelta hn C L hc hK (T := T) P

def gross_parentGap := max 0 (Δ + savings L P - headCoeff * parentRate E)
theorem gross_gap_low (h : lowParent L P) :
    gross_parentGap hn C L hc hK (T := T) P ≤ headCoeff * (𝕄).lowNeed (poleFee P) := by
  unfold gross_parentGap Cell.lowNeed
  refine max_le (mul_nonneg head_nn (le_max_left _ _)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) head_nn)
  change Δ + savings L P - headCoeff * parentRate E ≤
    headCoeff * (F * ((𝕄).loss - (𝕄).extraDebit (poleFee P)) - parentRate E)
  linarith only [low_delta hn C L hc hK (T := T) P h]

theorem gross_gap_low_forces (h : lowParent L P) (hp : 0 < gross_parentGap hn C L hc hK (T := T) P) :
    0 < (𝕄).lowNeed (poleFee P) := by
  by_contra hh
  exact hp.not_ge ((gross_gap_low hn C L hc hK P h).trans
    (mul_nonpos_of_nonneg_of_nonpos head_nn (le_of_not_gt hh)))

theorem gross_gap_categories (h : lowParent L P) (hp : 0 < gross_parentGap hn C L hc hK (T := T) P) :
    ((𝕄).large.card = 2 ∨ (𝕄).large.card = 3) ∧
      ((𝕄).NoSplit (edgeGraph (C.tree P)) →
        E < 0.093 ∧ ∃ v w, v ≠ w ∧ (𝕄).large = {v,w} ∧ (𝕄).Eligible (poleFee P) v w) := by
  have hg := gross_gap_low_forces hn C L hc hK P h hp
  have he := parent_excess_nn P hx
  refine ⟨(𝕄).gap_count (fun u _ => poleFee_nn P hx u) he h.2.2 hg,?_⟩
  intro hd
  obtain ⟨ht,v,w,hvw,hpair,hE⟩ := (𝕄).gap_pair (child_connected C P) hd
    (fun u _ => poleFee_nn P hx u) he h.2.2 hg
  refine ⟨ht,v,w,hvw,?_,hE⟩
  rw [hpair]
  ext u
  simp
def gross_freeDebt : ℝ :=
  if 𝕣 ∈ P.P ∨ P.P ∈ L.removals then 0 else gross_parentGap hn C L hc hK (T := T) P

theorem gross_debt_nn : 0 ≤ gross_freeDebt hn C L hc hK (T := T) P := by
  unfold gross_freeDebt
  split
  · exact le_rfl
  exact le_max_left _ _

theorem gross_root (hr : 𝕣 ∈ P.P) : Δ + savings L P ≤ 0 := by
  rw [siteDelta,root_zero hn C L hc hK P hr,mul_zero]
  linarith only [localExtra_sum L P,best_nonpos L P]

theorem gross_charged (hm : P.P ∉ L.removals) :
    Δ + savings L P ≤ rateAt L P.P + gross_freeDebt hn C L hc hK (T := T) P := by
  rw [rateAt,gross_freeDebt]
  by_cases hr : 𝕣 ∈ P.P
  · rw [ite_eq_left (Or.inl hr),ite_eq_left (Or.inl hr),add_zero]
    exact gross_root hn C L hc hK P hr
  simp only [hr,hm,or_self,ite_false,gross_parentGap]
  rw [add_comm (headCoeff * _),← sub_le_iff_le_add]
  exact le_max_right _ _

end Reservations.Laminar.HeadSite
namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadTripod HeadT1
open scoped Classical
set_option maxHeartbeats 3800000
set_option maxRecDepth 5400

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (m : Piece (n+1) → ℝ)
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge d hx
local notation "W" => siteWeights C L hc hK (T := T) 𝕣
local notation "Δ" => siteDelta hn C L hc hK (T := T)



variable (en stop : Piece (n+1) → Prop)
local notation "ℤ" => routed hn C L hc hK (T:=T) 𝕣 en

variable (a : Piece (n+1) → ℝ)
theorem gross_routed (ok : FinalCredit C L m en) (P : d.Region) (ha : P.P ∈ L.removals) :
    Δ P + savings L P ≤ routedDebit hn C L hc hK (T:=T) m en P.P := by
  obtain ⟨hm,hm',he,hr0⟩ := ok P.P ha
  by_cases hr : 𝕣 ∈ P.P
  · exact (gross_root hn C L hc hK P hr).trans (add_nonneg
      (mul_nonneg head_nn (by rw [hr0 hr,zero_div,sub_zero];exact routed_nn hn C L hc hK 𝕣 en _)) (surcharge_nn _ _))
  rcases hm.eq_or_lt with h|h
  · rw [routedDebit,← h,surcharge,ite_eq_right (lt_irrefl _),zero_div,sub_zero,add_zero]
    exact le_sub_iff_add_le.mp (routed_full hn C L hc hK en P ha)
  have hg := he.resolve_left h.ne'
  unfold routedDebit
  rw [surcharge,ite_eq_left h]
  exact (le_sub_iff_add_le.mp (routed_half hn C L hc hK en P hr ha hm' hg)).trans (add_le_add le_rfl (le_max_right _ _))

end Reservations.Laminar.HeadSite.Access
namespace Reservations.Laminar.HeadSite.Access
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1 HeadPole Column HeadTripod
open Exterior.Controls.Region (mixedBill mixedExtra phiBill φ phiBill_small_le Stage)
open Bands.Schedules Assembly
set_option maxHeartbeats 4200000
set_option maxRecDepth 6200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (m : Piece (n+1) → ℝ) (en : Piece (n+1) → Prop) (a : Piece (n+1) → ℝ) (P : d.Region)
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge d hx
local notation "W" => siteWeights C L hc hK (T:=T) 𝕣
local notation "𝕄" => restricted hn C L hc hK (T:=T) 𝕣 en P
local notation "I" => routed hn C L hc hK (T:=T) 𝕣 en P.P
local notation "E" => Grid.excess x P.P
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "Δ" => siteDelta hn C L hc hK (T:=T) P
theorem gross_activation_full (hr : 𝕣 ∉ P.P) (hs : P.P ∈ L.removals) (hu : E ≤ 0.24)
    (hm : support C L 𝕣 en P.P ≥ m P.P) :
    Δ + savings L P ≤ headCoeff*(I - m P.P + (3+(Column.phi:ℝ))*E/2) +
      halfExtra E + extraScore hn C L hc hK (T:=T) en P := by
  have h₀ := best_activation L P hr hs hu
  have h₁ := site_extra hn C L hc hK (T:=T) P
  rw [show (site_lossCell hn C L hc hK (T:=T) 𝕣 P).extraDebit (poleFee P) =
    (𝕄).extraDebit (poleFee P) by rfl] at h₁
  have h₂ := mul_le_mul_of_nonneg_left
    (restricted_delta hn C L hc hK (T:=T) 𝕣 en P hs) head_nn
  have he := parent_excess_nn P hx
  have h₃ := mix_conversion he (hu.trans (by norm_num [y]))
  have h₄ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (candidateD_nn L P) (F_le E)) head_nn
  have h₅ := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.5) he) (F_le E)) head_nn
  have h₆ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_max_right 0 ((𝕄).loss - (𝕄).extraDebit (poleFee P) - 1.5*E)) (F_nn he)) head_nn
  unfold siteDelta extraScore
  rw [routed,ite_eq_right hr]
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆,mul_le_mul_of_nonneg_left hm head_nn]

theorem gross_paid_activation (ok : FinalCredit C L m en) (ha : ∀ U ∈ L.removals, a U ∈ Set.Icc (0:ℝ) 1)
    (hs : P.P ∈ L.removals) :
    Δ + savings L P ≤ routedDebit hn C L hc hK (T:=T) m en P.P - (Column.mu:ℝ)*claim x m a P.P +
      activeDebt hn C L hc hK (T:=T) m en a P := by
  obtain ⟨ha₀,ha₁⟩ := ha _ hs
  have h := gross_routed hn C L hc hK (T:=T) m en ok P hs
  rcases (gain_nn E (m P.P) ha₀).eq_or_lt with h0|h0
  · have he : claim x m a P.P = 0 := h0.symm
    rw [activeDebt,he,ite_eq_right (fun h => lt_irrefl _ h.2),mul_zero,sub_zero,add_zero]
    exact h
  rw [activeDebt,ite_eq_left ⟨hs,h0⟩]
  have hc' : E ≤ 0.24 := by
    by_contra hh
    rw [gain,ite_eq_right hh] at h0
    exact lt_irrefl _ h0
  have hpos : 0 < m P.P - (3+(Column.phi:ℝ))*E := by
    by_contra hh
    rw [gain,ite_eq_left hc',max_eq_left (not_lt.mp hh),mul_zero] at h0
    exact lt_irrefl _ h0
  have hm : 0 < m P.P := by
    norm_num [Column.phi] at hpos
    linarith only [hpos,parent_excess_nn P hx]
  have hr : 𝕣 ∉ P.P := fun hr => hm.ne' ((ok _ hs).2.2.2 hr)
  have hh := gross_activation_full hn C L hc hK (T:=T) m en P hr hs hc' (ok _ hs).2.1
  have hf := mul_le_mul_of_nonneg_left hh ha₀
  have ho := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha₁)
  unfold routedDebit at ho ⊢
  rw [surcharge,ite_eq_left hm] at ho ⊢
  rw [claim,gain,ite_eq_left hc',max_eq_right hpos.le]
  unfold headCoeff at hf ho ⊢
  linarith only [hf,ho,mul_le_mul_of_nonneg_left (le_max_right 0 (halfExtra E)) ha₀]

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.gross_gap_categories
#print axioms Reservations.Laminar.HeadSite.gross_charged
#print axioms Reservations.Laminar.HeadSite.Access.gross_paid_activation
