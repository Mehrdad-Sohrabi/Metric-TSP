import Reservations.SiteScalars
import Reservations.MemberCharges

/-!
# Medium sites and two small members at high sites, from the site data

The draft's case analysis of Prop. `pair:payment` (§pair:proof) uses, at each site, a bound on
the increments net of the incidence payment `Y_i` that Lean does not yet produce: the contact
bound `(pair:inc)` summed over the members' contact mass, the capacity saving (`2θa_z` when all
increments are principal, otherwise `1/2` by the strong comparison), and at medium sites the
unused allocation or the attachment credit. We state each as an explicit hypothesis
(`MediumIncrementData`, `TwoSmallIncrementData`) and derive the class comparisons from the
scalar checks of `SiteScalars.lean`:

* `medium_site`: at a medium site, `siteCharge + S_b j + S e + γj/2 ≤ 0`, with `j ≤ y` the small
  and `e ≤ 1` the partner excess (both from eligibility);
* `mediumSites_of_data`, `mediumMembers_of_data`: the class statements `MediumSitesOpen`,
  `MediumMemberOpen` with the site credit this leaves; for the members' charges the credit is
  `memberCharge − (S_b j + S e) − γj/2`, which is positive at some admissible sites, since
  `memberCharge = c_Qχ[e+min(e,2)]` per member exceeds the draft's prices `S_b j + S e`;
* `twoSmall_site`: at a high site with two small members, `siteCharge + memberCharge ≤ 0`.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 4000000

variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-! ## Site quantities -/

/-- The two member excesses add up to the site's excess. -/
theorem sc_left_right (L : D.Schedules hx) (i : Fin L.m) :
    (L.trial i).left + (L.trial i).right = L.excess i := by
  have h := Grid.Hsite_eq L i
  rw [Grid.Hsite, Incidence.Trial.H] at h
  linarith

/-- Both members of a site are children of its region, so their excesses are nonnegative. -/
theorem sc_cut (L : D.Schedules hx) (i : Fin L.m) :
    0 ≤ (L.trial i).left ∧ 0 ≤ (L.trial i).right :=
  ⟨(L.site i).child_excess hx (L.U_mem i),(L.site i).child_excess hx (L.V_mem i)⟩

/-- The smaller and the larger member excess at a site. -/
def smallEx (L : D.Schedules hx) (i : Fin L.m) : ℝ := min (L.trial i).left (L.trial i).right
def largeEx (L : D.Schedules hx) (i : Fin L.m) : ℝ := max (L.trial i).left (L.trial i).right

theorem small_add_large (L : D.Schedules hx) (i : Fin L.m) :
    smallEx L i + largeEx L i = L.excess i := by
  rw [smallEx, largeEx, min_add_max]
  exact sc_left_right L i

/-- Below `f_H`, eligibility makes one member small and both excesses at most one. -/
theorem sc_eligible_medium (L : D.Schedules hx) (i : Fin L.m) (hz : (L.trial i).z < (fH:ℝ)) :
    smallEx L i ≤ (y:ℝ) ∧ largeEx L i ≤ 1 := by
  have h : (L.trial i).eligible Incidence.paperPolicy := (L.selected i).eligible
  obtain ⟨hs,-,ht⟩ := h
  constructor
  · rcases hs with hs | hs
    · exact (min_le_left _ _).trans hs
    · exact (min_le_right _ _).trans hs
  · by_contra hc'
    have hc := lt_of_not_ge hc'
    have haH : (aH:ℝ) < 1 := by exact_mod_cast (by decide +kernel : aH < 1)
    have hl : (L.trial i).large = largeEx L i := rfl
    have h1 : ¬ ((L.trial i).large ≤ Incidence.paperPolicy.aH) := by
      intro h'
      change (L.trial i).large ≤ (aH:ℝ) at h'
      linarith
    have h2 : ¬ ((L.trial i).large ≤ 1) := by
      intro h'
      linarith
    rw [Incidence.Policy.threshold, ite_eq_right h1, ite_eq_right h2] at ht
    change (fH:ℝ) ≤ (L.trial i).z at ht
    linarith

/-- The low-site fixed credit vanishes from `κ₀` on. -/
theorem sc_lowAllowance (L : D.Schedules hx) (i : Fin L.m) (hz : (k0:ℝ) ≤ (L.trial i).z) :
    Realized.lowAllowance L i = 0 := by
  unfold Realized.lowAllowance
  exact ite_eq_right (not_lt.2 hz)

theorem sc_siteCharge (L : D.Schedules hx) (i : Fin L.m) (hz : (k0:ℝ) ≤ (L.trial i).z) :
    siteCharge L (fun _ _ => 0) i = ((cQ:ℝ)*siteIncrement L i - siteY L (fun _ _ => 0) i) -
      scAllow (L.trial i).z (L.excess i) := by
  rw [siteCharge, allowance_eq_scAllow, sc_lowAllowance L i hz]
  ring

/-- One member's charge is at most twice its excess. -/
theorem sc_member_le (S : Finset (Fin (n+1))) {e : ℝ}
    (he : e = cutSum x S - 2) (h0 : 0 ≤ e) :
    Grid.excess x S + min (Grid.excess x S) 2 ≤ 2*e := by
  unfold Grid.excess
  split_ifs with hu
  · rw [min_eq_left (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  · have := min_le_left (cutSum x S - 2) 2
    linarith

theorem sc_memberCharge_le (L : D.Schedules hx) (i : Fin L.m) (hl : 0 ≤ (L.trial i).left)
    (hr : 0 ≤ (L.trial i).right) :
    memberCharge L i ≤ 2*(cQ:ℝ)*(chi:ℝ)*L.excess i := by
  have hU := sc_member_le (L.U i) (rfl : (L.trial i).left = _) hl
  have hV := sc_member_le (L.V i) (rfl : (L.trial i).right = _) hr
  have hcc : (0:ℝ) ≤ (cQ:ℝ)*(chi:ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ*chi)
  have := mul_le_mul_of_nonneg_left (add_le_add hU hV) hcc
  rw [← sc_left_right L i]
  unfold memberCharge
  linarith

/-! ## Medium sites -/

/-- **The medium-site data** (draft, "Medium rates"): the increments net of `Y_i` fit the
allocation `a_z(2+2z+2θ+E)`, less the capacity saving `min(1/2,2θc)` (all increments
principal, or the strong comparison) and less the unused allocation or attachment credit
`min(γ(1-z),c(1+κ₀))` at the small member. Here `a_z = c_Qα(z)`, `c = c_Qα(κ₀)`. -/
def MediumIncrementData (L : D.Schedules hx) (i : Fin L.m) : Prop :=
  (cQ:ℝ)*siteIncrement L i - siteY L (fun _ _ => 0) i ≤
    (cQ:ℝ)*scAlpha (L.trial i).z*(2+2*(L.trial i).z+2*(theta:ℝ)+L.excess i) -
    min (1/2) (2*(theta:ℝ)*((cQ:ℝ)*scAlpha (k0:ℝ))) -
    min ((gamma:ℝ)*(1-(L.trial i).z)) ((cQ:ℝ)*scAlpha (k0:ℝ)*(1+(k0:ℝ)))

/-- The draft's prices at a medium site: the nonmixed exterior prices `S_b j + S e` and the
tail `γj/2` of the small member. -/
def mediumPrice (L : D.Schedules hx) (i : Fin L.m) : ℝ :=
  (scSb:ℝ)*smallEx L i + (scS:ℝ)*largeEx L i + (gamma:ℝ)*smallEx L i/2

/-- **Medium site.** With the site data, the site pays the draft's member prices and the tail. -/
theorem medium_site (L : D.Schedules hx) (i : Fin L.m) (hz0 : (k0:ℝ) ≤ (L.trial i).z)
    (hz1 : (L.trial i).z < (fH:ℝ)) (data : MediumIncrementData L i) :
    siteCharge L (fun _ _ => 0) i + mediumPrice L i ≤ 0 := by
  obtain ⟨hl,hr⟩ := sc_cut L i
  obtain ⟨hj1,he1⟩ := sc_eligible_medium L i hz1
  have hj0 : 0 ≤ smallEx L i := le_min hl hr
  have he0 : 0 ≤ largeEx L i := hl.trans (le_max_left _ _)
  have hc := medium_check hz0 hz1.le hj0 hj1 he0 he1
  rw [small_add_large] at hc
  rw [sc_siteCharge L i hz0, mediumPrice]
  unfold MediumIncrementData at data
  linarith

/-- The medium class of `PairCharges`, with the site credit `-(S_b j + S e + γj/2)`. -/
theorem mediumSites_of_data (L : D.Schedules hx) (g : Fin L.m → ℝ)
    (data : ∀ i, (k0:ℝ) ≤ (L.trial i).z → (L.trial i).z < (fH:ℝ) → MediumIncrementData L i)
    (hg : ∀ i, (k0:ℝ) ≤ (L.trial i).z → (L.trial i).z < (fH:ℝ) → -mediumPrice L i ≤ g i) :
    MediumSitesOpen L g := by
  intro i hz0 hz1
  have := medium_site L i hz0 hz1 (data i hz0 hz1)
  linarith [hg i hz0 hz1]

/-- The medium class of `MemberCharges`: the credit needed is the excess of the members' charge
over the draft's prices. -/
theorem mediumMembers_of_data (L : D.Schedules hx) (g : Fin L.m → ℝ)
    (data : ∀ i, (k0:ℝ) ≤ (L.trial i).z → (L.trial i).z < (fH:ℝ) → MediumIncrementData L i)
    (hg : ∀ i, (k0:ℝ) ≤ (L.trial i).z → (L.trial i).z < (fH:ℝ) →
      memberCharge L i - mediumPrice L i ≤ g i) :
    MediumMemberOpen L g := by
  intro i hz0 hz1
  have := medium_site L i hz0 hz1 (data i hz0 hz1)
  linarith [hg i hz0 hz1]

/-! ## Two small members at a high site -/

/-- **The two-small data** (draft, "two small members at high rates"): with no pools the
increments net of `Y_i` fit `a_z(2+2z+2θ+E)`, with any coefficient `α' ≤ 1` that is at most
`qz/(1-z)` up to `z = 1/2`. -/
def TwoSmallIncrementData (L : D.Schedules hx) (i : Fin L.m) : Prop :=
  ∃ α' : ℝ, α' ≤ 1 ∧ ((L.trial i).z ≤ 1/2 → α' ≤ (scQ:ℝ)*(L.trial i).z/(1-(L.trial i).z)) ∧
    (cQ:ℝ)*siteIncrement L i - siteY L (fun _ _ => 0) i ≤
      (cQ:ℝ)*α'*(2+2*(L.trial i).z+2*(theta:ℝ)+L.excess i)

/-- **Two small members at a high site.** With the site data the site pays the members'
charges of `MemberCharges` with no further credit. -/
theorem twoSmall_site (L : D.Schedules hx) (i : Fin L.m) (hz0 : (fH:ℝ) ≤ (L.trial i).z)
    (hl : (L.trial i).left ≤ (y:ℝ)) (hr : (L.trial i).right ≤ (y:ℝ))
    (data : TwoSmallIncrementData L i) :
    siteCharge L (fun _ _ => 0) i + memberCharge L i ≤ 0 := by
  obtain ⟨α',hα1,hαq,hd⟩ := data
  obtain ⟨hl0,hr0⟩ := sc_cut L i
  have hk : (k0:ℝ) ≤ (fH:ℝ) := by exact_mod_cast (by decide +kernel : k0 ≤ fH)
  have hE := sc_left_right L i
  have hc := twoSmall_check' (E := L.excess i) hz0 (by linarith) (by linarith) hα1 hαq
  have hm := sc_memberCharge_le L i hl0 hr0
  rw [sc_siteCharge L i (hk.trans hz0)]
  linarith

end Reservations.Assembly
