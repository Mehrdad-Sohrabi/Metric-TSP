import Reservations.SiteAccessLedger
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Pricing the activation fraction at formation
The additional saving is affordable from every nonexceptional
removed cell. Only excess loss on the designated rows enters the
additional proposal term. Its factor is exactly the chosen fraction.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1 HeadPole Column HeadTripod
open Exterior.Controls.Region (mixedBill mixedExtra phiBill φ phiBill_small_le Stage)
open Bands.Schedules Assembly
set_option maxHeartbeats 4200000
set_option maxRecDepth 6200

def gain (e m a : ℝ) :=
  if e ≤ 0.24 then (gamma:ℝ)/2*a*max 0 (m-(3+(Column.phi:ℝ))*e) else 0

theorem gain_le {e m a : ℝ} (he : 0 ≤ e) (ha : a ≤ 1) :
    gain e m a ≤ (gamma:ℝ)*max 0 (m-3*e)/2 := by
  have hh := mul_nonneg gamma_nn (le_max_left 0 (m-3*e))
  rw [gain]
  split
  · have h : max 0 (m-(3+(Column.phi:ℝ))*e) ≤ max 0 (m-3*e) := by
      exact max_le_max le_rfl (by norm_num [Column.phi]; linarith only [he])
    have hh' := (mul_le_of_le_one_left (le_max_left 0 (m-(3+(Column.phi:ℝ))*e)) ha).trans h
    linarith only [mul_le_mul_of_nonneg_left hh' gamma_nn]
  linarith only [hh]

theorem gain_nn {a : ℝ} (e m : ℝ) (ha : 0 ≤ a) : 0 ≤ gain e m a := by
  rw [gain]
  split
  · exact mul_nonneg (mul_nonneg (div_nonneg gamma_nn zero_le_two) ha) (le_max_left _ _)
  exact le_rfl

theorem mix_conversion {e : ℝ} (he : 0 ≤ e) (hy : e ≤ (y:ℝ)) :
    (cStar:ℝ)*mixedBill e - (cQ:ℝ)*phiBill e ≤ halfExtra e + headCoeff*(Column.phi:ℝ)*e/2 := by
  have hφ : φ = ((Column.phi:ℚ):ℝ) := by norm_num [φ,Column.phi]
  have hm : mixedBill e ≤ φ*e := by
    have h : mixedBill e = phiBill e := by simp only [mixedBill,phiBill,ite_eq_left hy]
    rw [h]
    exact phiBill_small_le he hy
  have hc : (cStar:ℝ) = (cQ:ℝ)+headCoeff := by simp [headCoeff,cStar]
  have hnn : 0 ≤ (cStar:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cStar)
  rw [hφ] at hm
  rw [halfExtra,hφ]
  linarith only [mul_le_mul_of_nonneg_left hm hnn,
    congrArg (fun z => z*(Column.phi:ℝ)*e) hc]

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

theorem best_activation (hr : 𝕣 ∉ P.P) (hs : P.P ∈ L.removals) (hu : E ≤ 0.24) :
    priceChange L (bestSplit L) P + headCoeff * candidateD L P + (cQ:ℝ)*phiBill E ≤
      (cStar:ℝ)*mixedBill E := by
  have hp : eligibleRegion P := ⟨hr,hu.trans_lt (by norm_num)⟩
  have ha : admitted P .full := ⟨fun _ => hu.trans (by norm_num),fun nh => (nh hp).elim⟩
  have h := best_le L P .full ha
  simp only [HeadT1.offer,priceChange,tariffBase,Stage.Split.penalty,Stage.Split.fraction,
    add_zero,one_mul,outside_eq,mixedRoom,ite_eq_left hs,mixedExtra,ite_eq_left hu] at h ⊢
  linarith only [h]

def extraScore :=
  headCoeff * (F * max 0 ((𝕄).loss - (𝕄).extraDebit (poleFee P) - 1.5*E))

theorem extraScore_nn : 0 ≤ extraScore hn C L hc hK (T:=T) en P :=
  mul_nonneg head_nn (mul_nonneg (F_nn (parent_excess_nn P hx)) (le_max_left _ _))

theorem activation_full (hr : 𝕣 ∉ P.P) (hs : P.P ∈ L.removals) (hu : E ≤ 0.24)
    (hm : support C L 𝕣 en P.P ≥ m P.P) :
    Δ ≤ headCoeff*(I - m P.P + (3+(Column.phi:ℝ))*E/2) +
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
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆,saves_nn L P,mul_le_mul_of_nonneg_left hm head_nn]

def claim (x : Vec (n+1)) (m a : Piece (n+1) → ℝ) (U : Piece (n+1)) :=
  gain (Grid.excess x U) (m U) (a U)

def activeDebt :=
  if P.P ∈ L.removals ∧ 0 < claim x m a P.P then
    a P.P * extraScore hn C L hc hK (T:=T) en P else 0

theorem paid_activation (ok : FinalCredit C L m en) (ha : ∀ U ∈ L.removals, a U ∈ Set.Icc (0:ℝ) 1)
    (hs : P.P ∈ L.removals) :
    Δ ≤ routedDebit hn C L hc hK (T:=T) m en P.P - (Column.mu:ℝ)*claim x m a P.P +
      activeDebt hn C L hc hK (T:=T) m en a P := by
  obtain ⟨ha₀,ha₁⟩ := ha _ hs
  have h := routed_delta hn C L hc hK (T:=T) m en ok P hs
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
  have hh := activation_full hn C L hc hK (T:=T) m en P hr hs hc' (ok _ hs).2.1
  have hf := mul_le_mul_of_nonneg_left hh ha₀
  have ho := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha₁)
  unfold routedDebit at ho ⊢
  rw [surcharge,ite_eq_left hm] at ho ⊢
  rw [claim,gain,ite_eq_left hc',max_eq_right hpos.le]
  unfold headCoeff at hf ho ⊢
  linarith only [hf,ho,mul_le_mul_of_nonneg_left (le_max_right 0 (halfExtra E)) ha₀]

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.paid_activation
