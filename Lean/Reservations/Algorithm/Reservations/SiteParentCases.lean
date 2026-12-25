import Reservations.SiteHeadResidual
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The local second-drop rates at surviving parents
The lower bound 1.5 on the 76 rational coefficients is checked entry
by entry, including the lookup convention at each breakpoint. Large
parents get the last explicit rate after the restoration deduction.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open TSPGap RecursiveTSP Finset Classical Column Grid Bands HeadPole HeadT1
set_option maxHeartbeats 3600000
set_option maxRecDepth 16384

def validRates : ℚ → List (ℚ × ℚ) → Bool
  | l, [] => decide (l = 0.093)
  | l, (r,q)::t => decide ((1.5:ℚ) ≤ 1.5+(1-K/q)*(1/(2*l)-1)) && validRates r t

theorem valid_table : validRates y0 headData = true := by decide +kernel

theorem lookup_lower {e : ℝ} (he : e < 0.093)
    (l : ℚ) (rows : List (ℚ × ℚ)) (h : validRates l rows = true) (hs : (l:ℝ) ≤ e) :
    1.5 ≤ Child.lookup e l rows := by
  induction rows generalizing l with
  | nil =>
    simp [validRates] at h
    rw [h] at hs
    norm_num at hs he
    linarith only [hs,he]
  | cons pair rows ih =>
    obtain ⟨r,q⟩ := pair
    rw [validRates,Bool.and_eq_true] at h
    rw [Child.lookup]
    split
    · exact of_decide_eq_true h.1
    · rename_i hr
      exact ih r h.2 (le_of_not_ge hr)

theorem coeff_ge {e : ℝ} (hl : (y0:ℝ) < e) (hu : e < 0.093) :
    1.5 ≤ Child.coeff e := by
  have h := (Rat.cast_le (K := ℝ)).mpr (lookup_lower hu y0 headData valid_table hl.le)
  norm_num at h
  rw [show (1.5:ℝ) = 3/2 by norm_num]
  exact h

def parentRate (e : ℝ) :=
  if e ≤ (y0:ℝ) then 1.5 * e * Child.distribution e
  else Child.loss (Child.coeff e) e + max 0 (2-e)/1272 - e/2

theorem parent_fine {e : ℝ} (hl : (y0:ℝ) < e) (hu : e < 0.093) :
    parentRate e = Child.coeff e * e := by
  rw [parentRate,ite_eq_right hl.not_ge,Child.loss,ite_eq_left hu]
  ring

theorem parent_low {e : ℝ} (hl : 0.093 ≤ e) (hu : e ≤ (y:ℝ)) :
    parentRate e = (1+e)/2 := by
  have h : (y0:ℝ) < e := lt_of_lt_of_le (by norm_num [y0]) hl
  rw [parentRate,ite_eq_right h.not_ge,Child.loss,ite_eq_right hl.not_gt,ite_eq_left hu]
  ring

theorem parent_middle {e : ℝ} (hl : (y:ℝ) < e) (hu : e < 0.4) :
    parentRate e = 1.5 * e - (0.009 + 0.05*(e-0.282)) := by
  have h : (y0:ℝ) < e := lt_trans (by norm_num [y0,y]) hl
  have h' : 0.093 < e := lt_trans (by norm_num [y]) hl
  rw [parentRate,ite_eq_right h.not_ge,Child.loss,ite_eq_right h'.le.not_gt,
    ite_eq_right hl.not_ge,ite_eq_left hu]
  ring

theorem parent_high {e : ℝ} (hl : 0.4 ≤ e) :
    parentRate e = 2 + e - Child.localRebate e := by
  have h : (y0:ℝ) < e := lt_of_lt_of_le (by norm_num [y0]) hl
  have h' : 0.093 < e := lt_of_lt_of_le (by norm_num) hl
  have hy : (y:ℝ) < e := lt_of_lt_of_le (by norm_num [y]) hl
  rw [parentRate,ite_eq_right h.not_ge,Child.loss,ite_eq_right h'.le.not_gt,
    ite_eq_right hy.not_ge,ite_eq_right hl.not_gt]
  ring

theorem rate_low_enough {e : ℝ} (he : 0 ≤ e) (hy : e ≤ (y:ℝ)) :
    Child.distribution e * (1.5*e) ≤ parentRate e := by
  rcases le_or_gt e (y0:ℝ) with hs|hs
  · rw [parentRate,ite_eq_left hs,mul_comm]
  have hu := mul_le_of_le_one_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.5) he) (F_le e)
  rcases lt_or_ge e 0.093 with hl|hl
  · rw [parent_fine hs hl]
    exact hu.trans (mul_le_mul_of_nonneg_right (coeff_ge hs hl) he)
  rw [parent_low hl hy]
  norm_num [y] at hy
  linarith only [hu,hy]

theorem parent_nn {e : ℝ} (he : 0 ≤ e) : 0 ≤ parentRate e := by
  rcases le_or_gt e (y:ℝ) with hy|hy
  · exact (mul_nonneg (F_nn he) (mul_nonneg (by norm_num) he)).trans (rate_low_enough he hy)
  rcases lt_or_ge e 0.4 with hl|hl
  · rw [parent_middle hy hl]
    norm_num [y] at hy
    linarith only [hy]
  rw [parent_high hl,Child.localRebate]
  split
  · linarith only [hl,min_le_left (0.7115:ℝ) (0.793-0.140*e)]
  · rw [max_def]
    split <;> linarith

theorem parent_price {e b a k : ℝ} (he : 0 ≤ e) (hk : 0 ≤ k)
    (h : b = (chi:ℝ)*a - (1-(chi:ℝ))*k) :
    b * (headCoeff * parentRate e) ≤ own e b a := by
  have hb : (mu:ℝ)*b ≤ a := by
    rw [h]
    norm_num [mu,chi,rho]
    linarith only [hk]
  have hpay := mul_le_mul_of_nonneg_right hb (mul_nonneg gamma_nn (parent_nn he))
  unfold own parentRate headCoeff
  unfold parentRate at hpay
  split_ifs at hpay ⊢ <;> linarith only [hpay]

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.parent_price

end

/-!
# Identifying the unpaid low-parent cases of the physical matrix
Outside a pair or triple of large children the direct price always
pays. If the split test fails, a positive residual forces the
published two-pole eligibility test strictly below 0.093.
-/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset Column HeadPole HeadSite
open scoped Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 6000

variable {I V : Type*} [Fintype V] (D : Cell I V) {G : SimpleGraph V}
local notation "F" => Child.distribution D.e

omit [Fintype V] in
def lowNeed (j : V → ℝ) := max 0 (F * (D.loss - D.extraDebit j) - parentRate D.e)

omit [Fintype V] in
theorem gap_positive {j : V → ℝ} (he : 0 ≤ D.e) (hy : D.e ≤ (y:ℝ))
    (h : 0 < D.lowNeed j) :
    D.extraDebit j + 3/2 * D.e < D.loss := by
  have h' := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  by_contra hn
  have hh : D.loss-D.extraDebit j ≤ 1.5*D.e := by linarith only [hn]
  have hu := mul_le_mul_of_nonneg_left hh (F_nn he)
  linarith only [hu,h',rate_low_enough he hy]

theorem gap_count {j : V → ℝ} (hj : ∀ v ∈ D.rem, 0 ≤ j v)
    (he : 0 ≤ D.e) (hy : D.e ≤ (y:ℝ)) (h : 0 < D.lowNeed j) :
    D.large.card = 2 ∨ D.large.card = 3 := by
  have h' := D.gap_positive he hy h
  have hd := D.fee_le_extra j hj
  by_cases hs : D.large.card ≤ 1
  · linarith only [D.small hs,h',hd,he]
  by_cases hm : 4 ≤ D.large.card
  · have hl := D.many hm
    norm_num [y] at hy
    linarith only [hl,h',hd,hy]
  omega

theorem gap_pair (hc : G.Preconnected) (hd : D.NoSplit G)
    {j : V → ℝ} (hj : ∀ v ∈ D.rem, 0 ≤ j v)
    (he : 0 ≤ D.e) (hy : D.e ≤ (y:ℝ)) (h : 0 < D.lowNeed j) :
    D.e < 0.093 ∧ ∃ v w, v ≠ w ∧ D.large = {v,w} ∧ D.Eligible j v w := by
  have h' := D.gap_positive he hy h
  have hl : D.large.card = 2 := by
    rcases D.gap_count hj he hy h with hp|ht
    · exact hp
    have hu := D.three_spill hc ht.ge
    rw [D.spill_zero hd] at hu
    linarith only [h',hu,D.fee_le_extra j hj]
  obtain ⟨v,w,hvw,hl'⟩ := card_eq_two.mp hl
  have hv := D.large_sub (show v ∈ D.large by simp [hl'])
  have hw := D.large_sub (show w ∈ D.large by simp [hl'])
  constructor
  · by_contra hn
    have ht := D.away_poles hvw hv hw
    have ha := D.lesser_le_excess hc hd hvw hv hw
    have h₁ : 0 ≤ min (1/2) (D.topDef v + j v) :=
      le_min (by norm_num) (add_nonneg (le_max_left _ _) (hj v hv))
    have h₂ : 0 ≤ min (1/2) (D.topDef w + j w) :=
      le_min (by norm_num) (add_nonneg (le_max_left _ _) (hj w hw))
    have hb : D.loss-D.extraDebit j ≤ (1+D.e)/2 := by
      rw [D.two_extra hvw hl' j hj]
      linarith only [ht,ha,h₁,h₂]
    have hp := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
    rw [parent_low (le_of_not_gt hn) hy] at hp
    linarith only [hp,mul_le_mul_of_nonneg_left hb (F_nn he),
      mul_le_of_le_one_left (by linarith only [he] : 0 ≤ (1+D.e)/2) (F_le D.e)]
  refine ⟨v,w,hvw,hl',D.eligible_of_gap hc hd he hvw hl' j hj ?_⟩
  have hr : relief D.e = 0 := by
    unfold relief
    rw [ite_eq_right (fun ht => ?_)]
    norm_num [y] at hy
    linarith only [ht.1,hy]
  rw [hr,sub_zero]
  exact h'

end Reservations.Laminar.HeadTripod.Cell
#print axioms Reservations.Laminar.HeadTripod.Cell.gap_pair

end

/-!
# Which surviving cells still need a tour score?
Use the original matrix, including supplementary assignments. In
the low interval the four-or-more and at-most-one cases cost no
additional score. High cells with a sufficiently large child or
enough first-drop exterior mass also need no score.
-/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset
open scoped Classical
variable {I V : Type*} (D : Cell I V)

theorem loss_cut : D.loss ≤ ∑ v ∈ D.rem, D.b v := by
  have h := D.away (empty_subset D.rem)
  simp only [sum_empty, zero_sub, sdiff_empty] at h
  exact h.trans (add_le_of_nonpos_left (sum_nonpos fun i hi => neg_nonpos.mpr (D.keep_nn i hi)))

theorem loss_minus {v : V} (hv : v ∈ D.rem) :
    D.loss ≤ (∑ u ∈ D.rem, D.b u) - D.b v := by
  refine (D.fixed hv).trans_eq ?_
  rw [eq_sub_iff_add_eq]
  simpa only [sum_singleton] using sum_sdiff (f := D.b) (singleton_subset_iff.mpr hv)

end Reservations.Laminar.HeadTripod.Cell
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

def parentGap := max 0 (Δ - headCoeff * parentRate E)

theorem saves_nn : 0 ≤ savings L P :=
  sum_nonneg fun _ _ => saved_nn (P.outer_nn hx _) _

theorem low_delta (h : lowParent L P) :
    Δ ≤ headCoeff * (F * ((𝕄).loss - (𝕄).extraDebit (poleFee P))) - savings L P := by
  have hd := site_extra hn C L hc hK (T := T) P
  have he := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (candidateD_nn L P) (F_le E)) head_nn
  rw [siteDelta,site_loss_eq]
  linarith only [hd,he,best_low L P h]

theorem gap_low (h : lowParent L P) :
    parentGap hn C L hc hK (T := T) P ≤ headCoeff * (𝕄).lowNeed (poleFee P) := by
  unfold parentGap Cell.lowNeed
  refine max_le (mul_nonneg head_nn (le_max_left _ _)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) head_nn)
  change Δ - headCoeff * parentRate E ≤
    headCoeff * (F * ((𝕄).loss - (𝕄).extraDebit (poleFee P)) - parentRate E)
  linarith only [low_delta hn C L hc hK (T := T) P h,saves_nn L P]

theorem gap_low_forces (h : lowParent L P) (hp : 0 < parentGap hn C L hc hK (T := T) P) :
    0 < (𝕄).lowNeed (poleFee P) := by
  by_contra hh
  exact hp.not_ge ((gap_low hn C L hc hK P h).trans
    (mul_nonpos_of_nonneg_of_nonpos head_nn (le_of_not_gt hh)))

theorem gap_categories (h : lowParent L P) (hp : 0 < parentGap hn C L hc hK (T := T) P) :
    ((𝕄).large.card = 2 ∨ (𝕄).large.card = 3) ∧
      ((𝕄).NoSplit (edgeGraph (C.tree P)) →
        E < 0.093 ∧ ∃ v w, v ≠ w ∧ (𝕄).large = {v,w} ∧ (𝕄).Eligible (poleFee P) v w) := by
  have hg := gap_low_forces hn C L hc hK P h hp
  have he := parent_excess_nn P hx
  refine ⟨(𝕄).gap_count (fun u _ => poleFee_nn P hx u) he h.2.2 hg,?_⟩
  intro hd
  obtain ⟨ht,v,w,hvw,hpair,hE⟩ := (𝕄).gap_pair (child_connected C P) hd
    (fun u _ => poleFee_nn P hx u) he h.2.2 hg
  refine ⟨ht,v,w,hvw,?_,hE⟩
  rw [hpair]
  ext u
  simp

theorem mass_after (hr : 𝕣 ∉ P.P) :
    (∑ v ∈ (𝕄).rem, (𝕄).b v) = 2 + E - (L.localPlan P).outside := by
  have ht : P.P ≠ univ := fun h => hr (h.symm ▸ mem_univ _)
  have h := (L.localPlan P).decompose P.outer
  rw [P.all_outer] at h
  change (∑ v ∈ remaining L P, P.outer (P.kid v)) = _
  rw [rem_sum L P P.outer,Grid.excess,ite_eq_right ht,Bands.Region.Schedule.outside]
  linarith only [h]

theorem outside_nn : 0 ≤ (L.localPlan P).outside :=
  sum_nonneg fun _ _ => add_nonneg (P.outer_nn hx _) (P.outer_nn hx _)

theorem high_loss (hl : 0.4 ≤ E) {b : ℝ} (hu : (𝕄).loss ≤ 2 + E - b)
    (hp : 0 < parentGap hn C L hc hK (T := T) P) :
    b < Child.localRebate E := by
  have hd : F = 1 := by rw [Child.distribution,min_eq_left (by linarith only [hl])]
  have hg := (lt_max_iff.mp hp).resolve_left (lt_irrefl _)
  rw [parent_high hl,siteDelta,site_loss_eq,hd,one_mul] at hg
  by_contra hn'
  have h : (𝕄).loss ≤ 2+E-Child.localRebate E := by linarith only [hu,hn']
  linarith only [hg,mul_le_mul_of_nonneg_left h head_nn,best_nonpos L P,localExtra_sum_nn L P]

theorem high_forces (hr : 𝕣 ∉ P.P) (hl : 0.4 ≤ E)
    (hp : 0 < parentGap hn C L hc hK (T := T) P) :
    E < 2 ∧ (L.localPlan P).outside < Child.localRebate E ∧
      ∀ v ∈ (𝕄).rem, (L.localPlan P).outside + (𝕄).b v < Child.localRebate E := by
  have hm := mass_after hn C L hc hK (T := T) P hr
  have h := high_loss hn C L hc hK P hl ((𝕄).loss_cut.trans_eq hm) hp
  refine ⟨?_,h,fun v hv => high_loss hn C L hc hK P hl ((𝕄).loss_minus hv |>.trans_eq ?_) hp⟩
  · by_contra hn'
    have ht : 2 ≤ E := le_of_not_gt hn'
    rw [Child.localRebate,ite_eq_right (by linarith only [ht]),max_eq_left (by linarith only [ht])] at h
    linarith only [h,outside_nn L P]
  rw [hm]
  ring

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.gap_categories
#print axioms Reservations.Laminar.HeadSite.high_forces

end
