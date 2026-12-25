import Reservations.BillFine

/-!
# The site data that Lean already supplies

The site classes of `pair:payment` were reduced (`SiteClassData.lean`) to one hypothesis per class
on the increments net of `Y_i`. This file derives what the current Lean data gives:

* `siteIncrement_le` (**contact-mass bound**): at every site of a full plan,
  `∑_v I_i(v) ≤ α(z)(2+2z+2b+E)`. Each positive increment at a contributing vertex is at most
  `α(z)` times the interval mass of a contact from one of the two members
  (`Safe.increase_contact`, the draft's `(pair:inc)`), or at most the load when `z ≥ 1-θ`
  (where `α = 1`); and the members' links to the other children are at most their cuts less the
  pair mass (`Region.links_off`). This is the draft's allocation `a_z(2+2z+2θ+E)` with `b ≤ θ`.
* `siteY_lower`: with the zero secondary credit of the official list,
  `Y_i ≥ R − (2d+ω_b)θ = −0.3104…` (and `Y_i ≥ 0` at primary sites).
* `twoSmall_site_lean`: hence the high sites with two small members satisfy
  `siteCharge + memberBill ≤ 0` from Lean data alone (`twoSmall_checkY'`: the scalar check still
  holds after paying the `Y` deficit; margin `0.369` after the factor `1-z` at `z = f_H`).
* `highBills_of_oneSmall`: the high class of `BillFineOpen` from the one-small obligation alone.

The medium class does not follow from these data: with the contact bound and `siteY_lower` only,
the medium margin is about `-0.75` at `z = κ₀`, `j = 0`, `e = 1`. It needs the draft's principal
capacity saving, the strong comparison (a nonzero secondary credit `ĉ_i`), and the unused
allocation or attachment credit.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules
set_option maxHeartbeats 4000000

/-- The deficit of `Y_i` at a secondary site with zero credit: `(2d+ω_b)θ − R`. -/
def scYd : ℚ := (2*d + rho/v)*theta - Column.R
def scH0Y : ℚ := scH0 - scYd
def scG0Y : ℚ := scG0 - scYd
def scTaY0 : ℚ := scH0Y + 2*y*scHE
def scTaY1 : ℚ := scHz - scH0Y - 2*y*scHE - scCq*(scC1+2*y)

theorem sc_highY_facts :
    0 ≤ scTaY0+scTaY1*fH-scTa2*fH^2 ∧ 0 ≤ scTaY0+scTaY1*(1/2)-scTa2*(1/2)^2 ∧
    0 ≤ (scH0Y-cQ*scC1)+(scHz-2*cQ)*(1/2)+(scHE-cQ)*(2*y) ∧
    0 ≤ (scG0Y-cQ*scC1)+(scGz-2*cQ)*(1-theta)+(scHE-cQ)*(2*y) := by
  decide +kernel

/-- **Two small members at a high site, after paying the `Y` deficit.** As `twoSmall_check'`
with `(2d+ω_b)θ − R` added to the cost. -/
theorem twoSmall_checkY' {z E α' : ℝ} (hz0 : (fH:ℝ) ≤ z) (hE0 : 0 ≤ E) (hE1 : E ≤ 2*(y:ℝ))
    (hα1 : α' ≤ 1) (hαq : z ≤ 1/2 → α' ≤ (scQ:ℝ)*z/(1-z)) :
    (cQ:ℝ)*α'*(2+2*z+2*(theta:ℝ)+E) + 2*(cQ:ℝ)*(chi:ℝ)*E + (scYd:ℝ) ≤ scAllow z E := by
  obtain ⟨f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23,
    f24,f25,f26⟩ := sc_high_facts
  obtain ⟨g13,g14,g19,g21⟩ := sc_highY_facts
  have hfh : (fH:ℝ) < 1/2 := by
    have g := sc_lt f1
    push_cast at g
    linarith
  have hht : (1/2:ℝ) < 1-theta := by
    have g := sc_lt f2
    push_cast at g
    linarith
  have hhpos : (0:ℝ) < Column.h := by exact_mod_cast f3
  have hh : (Column.h:ℝ) = 1-(fH:ℝ)-(theta:ℝ) := by exact_mod_cast f4
  have hcQ : (0:ℝ) ≤ cQ := by exact_mod_cast f10
  have hth : (0:ℝ) ≤ theta := by exact_mod_cast f24
  have hfH0 : (0:ℝ) ≤ fH := by exact_mod_cast f23
  have hy : (0:ℝ) ≤ y := by exact_mod_cast f22
  have hw : 0 ≤ scScore z E := by
    have g6 : (0:ℝ) ≤ 1+(Column.u:ℝ)-2*(ds:ℝ) := by exact_mod_cast f6
    have g7 : (0:ℝ) ≤ (ds:ℝ) := by exact_mod_cast f7
    have g5 : (0:ℝ) ≤ (1+(Column.u:ℝ)-2*(ds:ℝ))*(fH:ℝ)-ds-ds*(y:ℝ) := by exact_mod_cast f5
    have p1 := mul_nonneg g6 (sub_nonneg.2 hz0)
    have p2 := mul_nonneg g7 (show (0:ℝ) ≤ 2*(y:ℝ)-E by linarith)
    unfold scScore
    linarith
  have hpay : (Column.P:ℝ)*max (scScore z E) 0 - 24.55*max (-(scScore z E)) 0 =
      (Column.P:ℝ)*scScore z E := by
    rw [max_eq_left hw, max_eq_right (neg_nonpos.2 hw)]
    ring
  have hAmin : 0 ≤ (A:ℝ)*min E (hp:ℝ) :=
    mul_nonneg (by exact_mod_cast f8) (le_min hE0 (by exact_mod_cast f9))
  have hX : 0 ≤ 2+2*z+2*(theta:ℝ)+E := by linarith
  -- the affine part of the allowance after the members' charge, below the jump
  have hbelow : z < 1-(theta:ℝ) → scAllow z E - 2*(cQ:ℝ)*(chi:ℝ)*E - (scYd:ℝ) =
      (scH0Y:ℝ) + scHz*z + scHE*E + (A:ℝ)*min E (hp:ℝ) := by
    intro hzt
    have hpath : pathPrice z =
        2 + ((rho:ℝ)+B-z-(B:ℝ)*((1-z-(theta:ℝ))/(Column.h:ℝ)))/(v:ℝ) := by
      have m0 : max 0 (1-z-(theta:ℝ)) = 1-z-theta := max_eq_right (by linarith)
      have m1 : min 1 ((1-z-(theta:ℝ))/(Column.h:ℝ)) = (1-z-(theta:ℝ))/(Column.h:ℝ) := by
        apply min_eq_right
        rw [div_le_one hhpos]
        linarith
      have m2 : ¬ (1-(theta:ℝ) ≤ z) := by
        intro hc
        linarith
      unfold pathPrice
      rw [m0, m1, ite_eq_right m2]
      ring
    unfold scAllow
    rw [hpay, hpath, scFee_eq]
    simp only [scH0Y, scH0, scHz, scHE, scScore]
    push_cast
    ring
  by_cases hhalf : z ≤ 1/2
  · -- below `1/2`: `α(z) ≤ qz/(1-z)` and a concave quadratic after clearing `1-z`
    have h1z : 0 < 1 - z := by linarith
    have hlin := hbelow (by linarith)
    have hΦ : 0 ≤ ((scH0Y:ℝ) + scHz*z + scHE*E)*(1-z) - (scCq:ℝ)*z*((scC1:ℝ)+2*z+E) := by
      have hΨ : 0 ≤ (scTaY0:ℝ) + scTaY1*z - scTa2*z^2 :=
        sc_quad hfh hz0 hhalf (by exact_mod_cast f12) (by exact_mod_cast g13)
          (by have g := sc_le g14; push_cast at g; linarith)
      have hE' : 0 ≤ -(scHE:ℝ) + ((scHE:ℝ)+scCq)*z :=
        sc_lin hfh hz0 hhalf (by exact_mod_cast f15)
          (by have g := sc_le f16; push_cast at g; linarith)
      have id1 : ((scH0Y:ℝ) + scHz*z + scHE*E)*(1-z) - (scCq:ℝ)*z*((scC1:ℝ)+2*z+E) =
          ((scTaY0:ℝ) + scTaY1*z - scTa2*z^2) +
          (2*(y:ℝ)-E)*(-(scHE:ℝ) + ((scHE:ℝ)+scCq)*z) := by
        simp only [scTaY0, scTaY1, scTa2]
        push_cast
        ring
      rw [id1]
      have q1 := mul_nonneg (show (0:ℝ) ≤ 2*(y:ℝ)-E by linarith) hE'
      linarith
    have step1 : (cQ:ℝ)*α'*(2+2*z+2*(theta:ℝ)+E) ≤
        (cQ:ℝ)*((scQ:ℝ)*z/(1-z))*(2+2*z+2*(theta:ℝ)+E) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hαq hhalf) hcQ) hX
    have step2 : (cQ:ℝ)*((scQ:ℝ)*z/(1-z))*(2+2*z+2*(theta:ℝ)+E) ≤
        (scH0Y:ℝ) + scHz*z + scHE*E := by
      have hG : (cQ:ℝ)*((scQ:ℝ)*z/(1-z))*(2+2*z+2*(theta:ℝ)+E) =
          (scCq:ℝ)*z*((scC1:ℝ)+2*z+E)/(1-z) := by
        simp only [scCq, scC1]
        push_cast
        ring
      rw [hG, div_le_iff₀ h1z]
      linarith
    linarith
  · -- above `1/2`: `α(z) ≤ 1`, and the comparison is affine on each side of `1-θ`
    have hhalf' : (1/2:ℝ) < z := lt_of_not_ge hhalf
    have step1 : (cQ:ℝ)*α'*(2+2*z+2*(theta:ℝ)+E) ≤ (cQ:ℝ)*(2+2*z+2*(theta:ℝ)+E) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα1 hcQ) hX
      linarith
    have hE2 : (scHE:ℝ) - cQ ≤ 0 := by exact_mod_cast f18
    have pE := mul_nonneg_of_nonpos_of_nonpos hE2 (show E - 2*(y:ℝ) ≤ 0 by linarith)
    have hc1 : (scC1:ℝ) = 2+2*(theta:ℝ) := by
      simp only [scC1]
      push_cast
      ring
    by_cases hjump : z < 1-(theta:ℝ)
    · have hlin := hbelow hjump
      have hz2 : (0:ℝ) ≤ scHz-2*cQ := by exact_mod_cast f17
      have pz := mul_nonneg hz2 (show (0:ℝ) ≤ z-1/2 by linarith)
      have hcorner : (0:ℝ) ≤ ((scH0Y:ℝ)-cQ*scC1)+(scHz-2*cQ)*(1/2)+(scHE-cQ)*(2*(y:ℝ)) := by
        have g := sc_le g19
        push_cast at g
        linarith
      rw [hc1] at hcorner
      linarith
    · have hzt : 1-(theta:ℝ) ≤ z := le_of_not_gt hjump
      have hpath : pathPrice z = 2 + ((rho:ℝ)+B-z+((B:ℝ)-(chi:ℝ)*B))/(v:ℝ) := by
        have m0 : max 0 (1-z-(theta:ℝ)) = 0 := max_eq_left (by linarith)
        have m1 : min (1:ℝ) (0/(Column.h:ℝ)) = 0 := by
          rw [zero_div]
          exact min_eq_right zero_le_one
        unfold pathPrice
        rw [m0, m1, ite_eq_left hzt]
        ring
      have hlin : scAllow z E - 2*(cQ:ℝ)*(chi:ℝ)*E - (scYd:ℝ) =
          (scG0Y:ℝ) + scGz*z + scHE*E + (A:ℝ)*min E (hp:ℝ) := by
        unfold scAllow
        rw [hpay, hpath, scFee_eq]
        simp only [scG0Y, scG0, scGz, scHE, scScore]
        push_cast
        ring
      have hz2 : (0:ℝ) ≤ scGz-2*cQ := by exact_mod_cast f20
      have pz := mul_nonneg hz2 (show (0:ℝ) ≤ z-(1-(theta:ℝ)) by linarith)
      have hcorner : (0:ℝ) ≤ ((scG0Y:ℝ)-cQ*scC1)+(scGz-2*cQ)*(1-(theta:ℝ))+(scHE-cQ)*(2*(y:ℝ)) := by
        exact_mod_cast g21
      rw [hc1] at hcorner
      linarith


end Reservations.Grid

namespace Reservations.Bands.Region
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price

variable {n : ℕ} {c x : Vec n} {d : Bands c x} (R : Region d)

/-- A child's links to the children other than a second one are at most its cut less the mass
between the two. -/
theorem links_off (hx : x ∈ subtourLP n) {U V : Piece n} (hu : U ∈ R.children)
    (hv : V ∈ R.children) (hne : U ≠ V) :
    ∑ B ∈ R.children.erase V, R.link U B ≤ cutSum x U - pairSum x U V := by
  have hs := R.split hu
  have hup : R.above U V ≤ R.up U := by
    unfold up
    exact single_le_sum (fun B hb => R.above_nn hx hu hb) hv
  have hab : R.above U V = pairSum x U V - R.link U V := by
    unfold above mass
    rw [ite_eq_right hne]
  have he := add_sum_erase R.children (R.link U) hv
  have ho := R.outer_nn hx U
  linarith

namespace Schedule
variable {R} {s : Step n} {v : Piece n} (q : Schedule R R.children)

theorem visible_nonneg (hx : x ∈ subtourLP n) (v B : Piece n) : 0 ≤ q.visible v B := by
  unfold visible
  split
  · exact pairSum_nonneg hx.1 _ _
  · exact R.link_nn hx _ _

/-- The prior incidence at a final vertex is nonnegative at every step. -/
theorem time_nn (hx : x ∈ subtourLP n) (hv : v ∈ q.final) (hs : s ∈ q.steps) :
    0 ≤ q.time v s.live := by
  have h0 := q.time_initial hv
  have hle : ∑ B ∈ s.live, q.visible v B ≤ ∑ B ∈ R.children, q.visible v B :=
    sum_le_sum_of_subset_of_nonneg (q.initial s hs) (fun B _ _ => q.visible_nonneg hx v B)
  have h1 := R.outer_nn hx v
  have h2 := (q.bounds_unpriced hx hv).1
  unfold time at h0 ⊢
  linarith

/-- **The increment at a contributing vertex** is at most `α(z)` times its links to the two
members: the draft's `(pair:inc)` below `1-θ`, and the slope of `τ` above. -/
theorem rise_le_links (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hv : v ∈ q.contributes) (hz0 : 0 ≤ (s.trial x).z) (hz1 : (s.trial x).z ≤ 1) :
    q.rise Incidence.paperPolicy.θ v s ≤
      Incidence.alpha Incidence.paperPolicy.θ (s.trial x).z * (R.link s.U v + R.link s.V v) := by
  obtain ⟨hvf,-,-,⟨a,ha⟩,hsmall,-⟩ := mem_filter.mp hv
  have hn := Incidence.paperPolicy.theta_nn
  have hl := Incidence.paperPolicy.theta_lt
  have hU := R.link_nn hx s.U v
  have hV := R.link_nn hx s.V v
  have hm : R.load s v = R.link s.U v + R.link s.V v := rfl
  have hrise0 : 0 ≤ q.rise Incidence.paperPolicy.θ v s := le_max_left _ _
  have hα1 : Incidence.alpha Incidence.paperPolicy.θ (s.trial x).z ≤ 1 := by
    unfold Incidence.alpha
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hα0 : 0 ≤ Incidence.alpha Incidence.paperPolicy.θ (s.trial x).z := by
    unfold Incidence.alpha
    split_ifs with h1
    · exact zero_le_one
    · have hlt : (s.trial x).z < 1 := lt_of_le_of_ne hz1 h1
      exact le_min zero_le_one
        (div_nonneg (mul_nonneg (Incidence.odds_nonneg hn hl) hz0) (by linarith))
  by_cases hzt : (s.trial x).z < 1 - Incidence.paperPolicy.θ
  · rcases hrise0.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact mul_nonneg hα0 (add_nonneg hU hV)
    · obtain ⟨w,hw,-,-,-,himp⟩ := ha.increase_contact hx hq hsmall hs hpos
      obtain ⟨h1,h2⟩ := himp hzt
      have ht := q.time_nn hx hvf hs
      have hw' : R.link w v ≤ R.link s.U v + R.link s.V v := by
        rcases mem_insert.mp hw with rfl | hw
        · linarith
        · rw [mem_singleton.mp hw]
          linarith
      have p1 := mul_le_mul_of_nonneg_left hw' hα0
      have p2 := mul_nonneg (sub_nonneg.2 hα1) ht
      linarith
  · have hα : Incidence.alpha Incidence.paperPolicy.θ (s.trial x).z = 1 := by
      unfold Incidence.alpha
      split_ifs with h1
      · rfl
      · have hlt : (s.trial x).z < 1 := lt_of_le_of_ne hz1 h1
        apply min_eq_left
        rw [le_div_iff₀ (by linarith)]
        unfold Incidence.odds
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        nlinarith
    rw [hα, one_mul]
    unfold rise Incidence.increase
    have hm0 : 0 ≤ R.load s v := R.load_nn hx s v
    have hsl := Incidence.tau_slope hn hl hm0 (a := q.time v s.live)
    exact max_le (by linarith) (by linarith)

end Schedule
end Reservations.Bands.Region

namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 4000000

variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- **The contact-mass bound on the increments** at a site of a full plan:
`∑_v I_i(v) ≤ α(z)(2+2z+2b+E)`. -/
theorem siteIncrement_le (L : D.Schedules hx) (i : Fin L.m)
    (full : (L.localPlan (L.site i)).Full) :
    siteIncrement L i ≤ Incidence.alpha Incidence.paperPolicy.θ (L.trial i).z *
      (2 + 2*(L.trial i).z + 2*(L.trial i).b + L.excess i) := by
  have hs : L.step i ∈ (L.localPlan (L.site i)).steps := L.in_plan i
  obtain ⟨hx0,hb0,-,hfz⟩ := L.valid i
  have hf0 : (0:ℝ) ≤ (f:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ f)
  have hz0 : 0 ≤ ((L.step i).trial x).z := hf0.trans hfz
  have hz1 : ((L.step i).trial x).z ≤ 1 := by
    change 1 - (L.trial i).x - (L.trial i).b ≤ 1
    linarith
  set α := Incidence.alpha Incidence.paperPolicy.θ (L.trial i).z with hαdef
  have hα0 : 0 ≤ α := by
    rw [hαdef]
    unfold Incidence.alpha
    split_ifs with h1
    · exact zero_le_one
    · have hlt : (L.trial i).z < 1 := lt_of_le_of_ne hz1 h1
      exact le_min zero_le_one (div_nonneg (mul_nonneg (Incidence.odds_nonneg
        Incidence.paperPolicy.theta_nn Incidence.paperPolicy.theta_lt) hz0) (by linarith))
  have hne : (L.step i).U ≠ (L.step i).V := (L.selected i).adj.ne
  have hUf : (L.step i).U ∉ (L.localPlan (L.site i)).final :=
    (L.localPlan (L.site i)).end_not_final hs (mem_insert_self _ _)
  have hVf : (L.step i).V ∉ (L.localPlan (L.site i)).final :=
    (L.localPlan (L.site i)).end_not_final hs (mem_insert_of_mem (mem_singleton_self _))
  have hsum : siteIncrement L i ≤ ∑ v ∈ (L.localPlan (L.site i)).contributes,
      α * ((L.site i).link (L.step i).U v + (L.site i).link (L.step i).V v) :=
    sum_le_sum fun v hv => (L.localPlan (L.site i)).rise_le_links hx (full) hs hv hz0 hz1
  rw [← mul_sum, sum_add_distrib] at hsum
  have hsubU : (L.localPlan (L.site i)).contributes ⊆ (L.site i).children.erase (L.step i).V := by
    intro v hv
    have hvf := (mem_filter.mp hv).1
    exact mem_erase.mpr ⟨fun he => hVf (he ▸ hvf),(L.localPlan (L.site i)).final_sub hvf⟩
  have hsubV : (L.localPlan (L.site i)).contributes ⊆ (L.site i).children.erase (L.step i).U := by
    intro v hv
    have hvf := (mem_filter.mp hv).1
    exact mem_erase.mpr ⟨fun he => hUf (he ▸ hvf),(L.localPlan (L.site i)).final_sub hvf⟩
  have hU : ∑ v ∈ (L.localPlan (L.site i)).contributes, (L.site i).link (L.step i).U v ≤
      cutSum x (L.step i).U - pairSum x (L.step i).U (L.step i).V :=
    (sum_le_sum_of_subset_of_nonneg hsubU fun v _ _ => (L.site i).link_nn hx _ _).trans
      ((L.site i).links_off hx (L.U_mem i) (L.V_mem i) hne)
  have hV : ∑ v ∈ (L.localPlan (L.site i)).contributes, (L.site i).link (L.step i).V v ≤
      cutSum x (L.step i).V - pairSum x (L.step i).V (L.step i).U :=
    (sum_le_sum_of_subset_of_nonneg hsubV fun v _ _ => (L.site i).link_nn hx _ _).trans
      ((L.site i).links_off hx (L.V_mem i) (L.U_mem i) hne.symm)
  have hcomm : pairSum x (L.step i).V (L.step i).U = pairSum x (L.step i).U (L.step i).V :=
    pairSum_comm x _ _
  have hid : 2 + 2*(L.trial i).z + 2*(L.trial i).b + L.excess i =
      (cutSum x (L.step i).U - pairSum x (L.step i).U (L.step i).V) +
      (cutSum x (L.step i).V - pairSum x (L.step i).V (L.step i).U) := by
    rw [hcomm]
    change 2 + 2*(1 - pairSum x (L.step i).U (L.step i).V - (L.trial i).b) + 2*(L.trial i).b +
      (cutSum x (L.step i).U + cutSum x (L.step i).V - 4) = _
    ring
  rw [hid]
  exact hsum.trans (mul_le_mul_of_nonneg_left (add_le_add hU hV) hα0)

/-- `Y_i` of any site with zero credit is at least `R − (2d+ω_b)θ`. -/
theorem sc_Y_lower (i : Incidence.Site) (D₀ : ℝ) (hc : i.credit = 0) (ha : 0 ≤ i.allocated)
    (had : i.allocated ≤ i.deficit) (hh : 0 ≤ i.high) (hb : i.b ≤ (theta:ℝ)) :
    -(scYd:ℝ) ≤ i.Y Incidence.paperRates D₀ := by
  have e1 : Incidence.paperRates.b₁ = 2.6 := rfl
  have e2 : Incidence.paperRates.b₀ = (share:ℝ) := rfl
  have e3 : Incidence.paperRates.ω = ((rho/v:ℚ):ℝ) := rfl
  have e4 : Incidence.paperRates.d = (d:ℝ) := rfl
  have e5 : Incidence.paperRates.R = (Column.R:ℝ) := rfl
  have hBp : Incidence.paperRates.Bp = ((2*(d-mu*gamma) -
      (2*(mu*gamma) + max (2*share) (rho/v))*theta : ℚ) : ℝ) := by
    simp only [Incidence.Rates.Bp, Incidence.paperRates]
    push_cast
    ring
  have g1 : (0:ℝ) ≤ 2*(share:ℝ) - ((rho/v:ℚ):ℝ) := by
    have := sc_le (by decide +kernel : (rho/v:ℚ) ≤ 2*share)
    push_cast at this ⊢
    linarith
  have g2 : (share:ℝ) ≤ (d:ℝ) := by exact_mod_cast (by decide +kernel : share ≤ d)
  have g3 : (0:ℝ) ≤ ((2*(d-mu*gamma) - (2*(mu*gamma) + max (2*share) (rho/v))*theta : ℚ) : ℝ) := by
    exact_mod_cast (by decide +kernel :
      (0:ℚ) ≤ 2*(d-mu*gamma) - (2*(mu*gamma) + max (2*share) (rho/v))*theta)
  have g4 : (0:ℝ) ≤ (scYd:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ scYd)
  have g5 : (0:ℝ) ≤ (Column.R:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.R)
  have g6 : (0:ℝ) ≤ 2*(d:ℝ) + ((rho/v:ℚ):ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ 2*d + rho/v)
  have hYd : (scYd:ℝ) = (2*(d:ℝ) + ((rho/v:ℚ):ℝ))*(theta:ℝ) - (Column.R:ℝ) := by
    simp only [scYd]
    push_cast
    ring
  have hdd : (share:ℝ)*i.allocated ≤ (d:ℝ)*i.deficit :=
    (mul_le_mul_of_nonneg_right g2 ha).trans (mul_le_mul_of_nonneg_left had
      ((by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ share) : (0:ℝ) ≤ share).trans g2))
  have hhigh : 0 ≤ (2.6:ℝ)*i.high := mul_nonneg (by norm_num) hh
  have hbn := i.nonneg
  unfold Incidence.Site.Y
  rw [e1,e2,e3,e4,e5]
  split_ifs with hq hD
  · have := mul_nonneg g1 hbn
    linarith
  · rw [hBp]
    have := mul_nonneg g1 hbn
    linarith
  · rw [hc]
    have hq1 : (1:ℝ) ≤ (i.q:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
    have p1 := mul_le_mul_of_nonneg_left hq1 g5
    have p2 := mul_le_mul_of_nonneg_left hb g6
    rw [hYd]
    linarith

/-- **`Y_i` with the official zero credit** is at least `R − (2d+ω_b)θ`. -/
theorem siteY_lower (L : D.Schedules hx) (i : Fin L.m) :
    -(scYd:ℝ) ≤ siteY L (fun _ _ => 0) i := by
  have hs : L.step i ∈ (L.localPlan (L.site i)).steps := L.in_plan i
  obtain ⟨ha,had⟩ := (L.localPlan (L.site i)).step_nn hx (fun _ => 0) hs
  have hb := (L.localPlan (L.site i)).theta hx (fun _ => 0) hs
  unfold siteY
  apply sc_Y_lower
  · rw [Bands.Region.Schedule.account, dite_eq_left hs]
    split_ifs <;> rfl
  · exact ha
  · exact had
  · rw [Bands.Region.Schedule.account, dite_eq_left hs]
    exact ((L.localPlan (L.site i)).high_bounds hx hs).1
  · exact hb

/-- **Two small members at a high site, from Lean data alone** (full plans): the site pays the
members' bills with no further credit. -/
theorem twoSmall_site_lean (L : D.Schedules hx) (i : Fin L.m)
    (full : (L.localPlan (L.site i)).Full) (hz0 : (fH:ℝ) ≤ (L.trial i).z)
    (hl : (L.trial i).left ≤ (y:ℝ)) (hr : (L.trial i).right ≤ (y:ℝ)) :
    siteCharge L (fun _ _ => 0) i + memberBill L i ≤ 0 := by
  obtain ⟨hl0,hr0⟩ := sc_cut L i
  obtain ⟨hx0,hb0,hbθ,hfz⟩ := L.valid i
  have hk : (k0:ℝ) ≤ (fH:ℝ) := by exact_mod_cast (by decide +kernel : k0 ≤ fH)
  have hE := sc_left_right L i
  have hinc := siteIncrement_le L i full
  have hY := siteY_lower L i
  set α := Incidence.alpha Incidence.paperPolicy.θ (L.trial i).z with hαdef
  have hz1 : (L.trial i).z ≤ 1 := by
    change 1 - (L.trial i).x - (L.trial i).b ≤ 1
    linarith
  have hf0 : (0:ℝ) ≤ (f:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ f)
  have hz0' : 0 ≤ (L.trial i).z := hf0.trans hfz
  have hodds : Incidence.odds Incidence.paperPolicy.θ = (scQ:ℝ) := by
    change (theta:ℝ)/(1-(theta:ℝ)) = _
    simp only [scQ]
    push_cast
    ring
  have hα1 : α ≤ 1 := by
    rw [hαdef]
    unfold Incidence.alpha
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hα0 : 0 ≤ α := by
    rw [hαdef]
    unfold Incidence.alpha
    split_ifs with h1
    · exact zero_le_one
    · have hlt : (L.trial i).z < 1 := lt_of_le_of_ne hz1 h1
      exact le_min zero_le_one (div_nonneg (mul_nonneg (Incidence.odds_nonneg
        Incidence.paperPolicy.theta_nn Incidence.paperPolicy.theta_lt) hz0') (by linarith))
  have hαq : (L.trial i).z ≤ 1/2 → α ≤ (scQ:ℝ)*(L.trial i).z/(1-(L.trial i).z) := by
    intro hh
    rw [hαdef]
    unfold Incidence.alpha
    rw [ite_eq_right (by intro he; linarith), hodds]
    exact min_le_right _ _
  have hc := twoSmall_checkY' (E := L.excess i) hz0 (by linarith) (by linarith) hα1 hαq
  have hm := (memberBill_le_memberCharge L i).trans (sc_memberCharge_le L i hl0 hr0)
  have hcq : (0:ℝ) ≤ (cQ:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ)
  have hb2 : (cQ:ℝ)*(α*(2 + 2*(L.trial i).z + 2*(L.trial i).b + L.excess i)) ≤
      (cQ:ℝ)*α*(2+2*(L.trial i).z+2*(theta:ℝ)+L.excess i) := by
    have := mul_le_mul_of_nonneg_left (show 2*(L.trial i).b ≤ 2*(theta:ℝ) by linarith)
      (mul_nonneg hcq hα0)
    nlinarith
  have hinc' := mul_le_mul_of_nonneg_left hinc hcq
  rw [sc_siteCharge L i (hk.trans hz0)]
  linarith

/-- **The high class of the bill list** from the one-small obligation and full plans. -/
theorem highBills_of_oneSmall (L : D.Schedules hx) (g : Fin L.m → ℝ)
    (full : ∀ R, (L.localPlan R).Full)
    (hg : ∀ i, (fH:ℝ) ≤ (L.trial i).z → (L.trial i).left ≤ (y:ℝ) →
      (L.trial i).right ≤ (y:ℝ) → 0 ≤ g i)
    (one : HighOneSmallBillOpen L g) : HighBillOpen L g := by
  intro i hz
  by_cases h : (L.trial i).left ≤ (y:ℝ) ∧ (L.trial i).right ≤ (y:ℝ)
  · exact (twoSmall_site_lean L i (full _) hz h.1 h.2).trans (hg i hz h.1 h.2)
  · exact one i hz h

end Reservations.Assembly
