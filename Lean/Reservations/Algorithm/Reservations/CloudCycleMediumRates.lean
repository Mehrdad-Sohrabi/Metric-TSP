import Reservations.SiteHighFunded

/-! # Keeping the medium and two-small restoration margins
The weak secondary and primary cases use the positive mate difference.
In the strong case the full secondary floor pays the same margin. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price Incidence Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 6600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n} {U V : Piece n}

theorem difference_floor (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hd : (Column.k0:ℝ) ≤ mateDifference x s) :
    0.073*(s.increase R : ℝ) + (if q.sideCredit s < 1 then 0 else 0.5) +
      0.245 ≤ q.incidencePay hx s := by
  have hm := mul_nonneg paperRates.b₁_nn (q.high_bounds hx hs).1
  obtain ⟨hR,hdR,hω,_,_,hW,hβ,_⟩ := paper_secondary_rates
  have hR0 : 0 ≤ paperRates.R := by linarith only [hR]
  have hd0 : 0 ≤ paperRates.d := hR0.trans hdR
  have hdm : 0.245 ≤ paperRates.R * mateDifference x s := by
    have hr := sc_le (by decide +kernel : 245/1000 ≤ Column.R*Column.k0)
    push_cast at hr
    change 0.245 ≤ (Column.R:ℝ)*mateDifference x s
    change (0:ℝ) ≤ (Column.R:ℝ) at hR0
    linarith only [hr,mul_le_mul_of_nonneg_left hd hR0]
  by_cases hp : s.increase R = 0
  · rw [q.sideCredit_primary hx hs hp,ite_eq_left zero_lt_one,hp,Nat.cast_zero]
    refine le_trans ?_ (q.primary_pay hx hs hp)
    have he := mul_nonneg hβ ((q.selected s hs).site_terms hx).2.1
    split
    · have hf := q.primary_deficit hx hs hp
      have ha := (q.bounded hx hs).1
      have hb := mul_nonneg (show 0 ≤ paperRates.d-paperRates.b₀ by
        linarith only [paperRates.gap,paperRates.mg_nn])
        (show 0 ≤ q.deficit s - mateDifference x s by linarith only [ha,hf])
      linarith only [hm,he,hb,hdm,mul_le_mul_of_nonneg_right hdR (q.mateDifference_nn hs)]
    · have hb : 1 ≤ paperRates.Bp := by
        have h := Grid.sc_le (by decide +kernel : 1 ≤ Sites.Bp)
        simp only [Sites.Bp,Sites.ωb,Rates.Bp,paperRates] at h ⊢
        push_cast at h ⊢
        rw [mul_assoc 2] at h
        exact h
      linarith only [hm,he,hb]
  by_cases hw : q.sideCredit s < 1
  · have h := q.secondary_pay hx hs hp
    rw [ite_eq_left hw] at h ⊢
    linarith only [h,hW,hm,hdm]
  rw [ite_eq_right hw]
  have hh := le_antisymm (q.sideCredit_bounds hx hs).2 (le_of_not_gt hw)
  have hb := q.strong_budget hx hs hh
  have ht : (s.trial x).b ≤ paperRates.θ := (q.selected _ hs).eligible.2.1
  have hθ := mul_nonneg (show 0 ≤ 2*paperRates.d+paperRates.ω by linarith only [hd0,hω])
    (sub_nonneg.mpr ht)
  have ha := mul_nonneg hd0 (sub_nonneg.mpr (q.bounded hx hs).2)
  have h₁ : (1:ℝ) ≤ s.increase R := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  have h₂ := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hR)
  have h₃ := sc_le (by decide +kernel : 818/1000 ≤ Sites.Bplus)
  push_cast at h₃
  linarith only [hb,hθ,ha,hm,h₂,h₃]

theorem medium_attached_exact (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (Column.k0:ℝ) ≤ (s.trial x).z) (hf : (s.trial x).z < (Column.fH:ℝ))
    (hu : U ∈ s.ends) (ha : q.canAssign s U V) :
      (Column.cQ:ℝ)*(∑ B ∈ q.contributes, q.rise thresholdQ B s) +
        (Column.gamma:ℝ)*(1-(s.trial x).z) ≤
      (Column.cQ:ℝ)*scAlpha (s.trial x).z*(∑ B ∈ q.contributes, R.load s B) +
        (Column.gamma:ℝ)*(1-(s.trial x).z-q.time V s.live) := by
  obtain ⟨hz0,hzt,heq,hk,hl,hγ⟩ := medium_multipliers hz hf
  have hα := hk.trans hl
  have hc : (0:ℝ) ≤ Column.cQ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.cQ)
  have hAssignment := ha
  obtain ⟨hv,hr,_,hm,hsave⟩ := ha
  have ht := q.time_nn hx (mem_filter.mp hv).1 hs
  have hz1 : (s.trial x).z ≤ 1 := by linarith only [hzt,paperPolicy.theta_nn]
  have total : scAlpha (s.trial x).z * R.load s V - q.rise thresholdQ V s ≤
      ∑ B ∈ q.contributes, (scAlpha (s.trial x).z * R.load s B - q.rise thresholdQ B s) := by
    refine single_le_sum (f := fun B => scAlpha (s.trial x).z * R.load s B - q.rise thresholdQ B s)
      (fun B hb => sub_nonneg.mpr ?_) hv
    rw [← heq]
    exact q.rise_le_links hx hq hs hb hz0 hz1
  rw [sum_sub_distrib,← mul_sum] at total
  have hlv : R.link U V ≤ R.load s V := by
    rcases mem_insert.mp hu with rfl|hu
    · exact le_add_of_nonneg_right (R.link_nn hx _ _)
    rw [mem_singleton.mp hu]
    exact le_add_of_nonneg_left (R.link_nn hx _ _)
  have hs' := mul_le_mul_of_nonneg_left hlv hα
  have hgain := mul_le_mul_of_nonneg_right hγ ht
  have saving : (1-scAlpha (s.trial x).z)*q.time V s.live ≤
      scAlpha (s.trial x).z * ∑ B ∈ q.contributes, R.load s B -
      (∑ B ∈ q.contributes, q.rise thresholdQ B s) := by
    linarith only [total,hsave,hs']
  linarith only [hgain,mul_le_mul_of_nonneg_left saving hc]

theorem medium_offer_exact (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (Column.k0:ℝ) ≤ (s.trial x).z) (hf : (s.trial x).z < (Column.fH:ℝ))
    (hu : U ∈ s.ends) {p : ℝ} (pool : q.mediumPool s U p) :
      (Column.cQ:ℝ)*(∑ B ∈ q.contributes, q.rise thresholdQ B s) +
        min ((Column.gamma:ℝ)*(1-(s.trial x).z))
          ((Column.cQ:ℝ)*scAlpha (Column.k0:ℝ)*(1+(Column.k0:ℝ))) ≤
      (Column.cQ:ℝ)*scAlpha (s.trial x).z*((s.trial x).H + 2*q.sideRoom s) +
        (Column.gamma:ℝ)*p := by
  have hQ : (0:ℝ) ≤ Column.cQ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.cQ)
  obtain ⟨_,_,_,hk,hl,_⟩ := medium_multipliers hz hf
  have ha := mul_nonneg hQ (hk.trans hl)
  rcases pool with ⟨rfl,he⟩|⟨V,hv,rfl,_⟩
  swap
  · have h := q.medium_attached_exact hx hq hs hz hf hu hv
    exact ((add_le_add_right (min_le_left _ _) _).trans h).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (q.both_capacity hx hs) ha) _)
  obtain ⟨V,hv,hends⟩ : ∃ V ∈ s.ends, s.ends = {U,V} := by
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨s.V,mem_insert_of_mem (mem_singleton_self _),rfl⟩
    rw [mem_singleton.mp hu]
    exact ⟨s.U,mem_insert_self _ _,pair_comm _ _⟩
  have hcap := q.single_capacity hx hs hz hv
  have hinc := q.medium_unused hx hq hs hz hf he hends
  have hk0 : (0:ℝ) ≤ Column.k0 := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.k0)
  have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hQ)
    (add_nonneg zero_le_one hk0)
  rw [mul_zero,add_zero]
  refine (add_le_add (mul_le_mul_of_nonneg_left hinc hQ) ((min_le_right _ _).trans hstep)).trans ?_
  rw [← mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left hcap ha

theorem medium_net_exact (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (Column.k0:ℝ) ≤ (s.trial x).z) (hf : (s.trial x).z < (Column.fH:ℝ))
    (hu : U ∈ s.ends) {p : ℝ} (pool : q.mediumPool s U p)
    (hd : (s.trial x).z < mateDifference x s) :
      (Column.cQ:ℝ)*(∑ B ∈ q.contributes, q.rise thresholdQ B s) +
        0.073*(s.increase R:ℝ) + 0.245 - q.incidencePay hx s - (Column.gamma:ℝ)*p ≤
      (Column.cQ:ℝ)*scAlpha (s.trial x).z*((s.trial x).H + 2*(Column.theta:ℝ)) -
        min (1/2) (2*(Column.theta:ℝ)*((Column.cQ:ℝ)*scAlpha (Column.k0:ℝ))) -
        min ((Column.gamma:ℝ)*(1-(s.trial x).z))
          ((Column.cQ:ℝ)*scAlpha (Column.k0:ℝ)*(1+(Column.k0:ℝ))) := by
  have h := q.medium_offer_exact hx hq hs hz hf hu pool
  have hy := q.difference_floor hx hs (hz.trans hd.le)
  unfold sideRoom at h
  by_cases hw : q.sideCredit s < 1
  · rw [ite_eq_left hw] at hy h
    have hQ : (0:ℝ) ≤ Column.cQ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.cQ)
    have hθ : (0:ℝ) ≤ Column.theta := paperPolicy.theta_nn
    obtain ⟨_,_,_,_,hl,_⟩ := medium_multipliers hz hf
    have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hQ)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hθ)
    have hmin := min_le_right (1/2:ℝ) (2*(Column.theta:ℝ)*((Column.cQ:ℝ)*scAlpha (Column.k0:ℝ)))
    linarith only [h,hy,hstep,hmin]
  · rw [ite_eq_right hw] at hy h
    have hmin := min_le_left (1/2:ℝ) (2*(Column.theta:ℝ)*((Column.cQ:ℝ)*scAlpha (Column.k0:ℝ)))
    linarith only [h,hy,hmin]

end Reservations.Bands.Region.Schedule

namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
open Exterior.Controls.Region hiding gamma f
open Bands.Region.Schedule
set_option maxHeartbeats 3000000
set_option maxRecDepth 6600
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

theorem medium_restore (L : D.Schedules hx) (i : Fin L.m) (full : (L.localPlan (L.site i)).Full)
    (hz : (k0:ℝ) ≤ (L.trial i).z) (hf : (L.trial i).z < (fH:ℝ))
    {p : ℝ} (pool : (L.localPlan (L.site i)).mediumPool (L.step i) (smallerEnd L i) p)
    (hd : (L.trial i).z < mateDifference x (L.step i)) :
    siteCharge L L.sideCredit i + memberBill L i + componentFees L i + 0.245 ≤
      (gamma:ℝ)*p := by
  obtain ⟨hl,hr⟩ := sc_cut L i
  obtain ⟨hj,he⟩ := sc_eligible_medium L i hf
  have hj0 : 0 ≤ smallEx L i := le_min hl hr
  have he0 : 0 ≤ largeEx L i := hl.trans (le_max_left _ _)
  have chk := medium_check hz hf.le hj0 hj he0 he
  rw [small_add_large] at chk
  have bill := memberBill_medium L i hf
  have h := (L.localPlan (L.site i)).medium_net_exact hx full
    (L.in_plan i) hz hf (smallerEnd_spec L i).1
    pool hd
  rw [siteCharge,allowance_eq_scAllow,sc_lowAllowance L i hz,componentFees]
  change (cQ:ℝ)*siteIncrement L i + 0.073*((L.step i).increase (L.site i):ℝ) + 0.245 -
      siteY L L.sideCredit i -
      (gamma:ℝ)*p ≤
    (cQ:ℝ)*scAlpha (L.trial i).z*(Hsite L i + 2*(theta:ℝ)) -
      min (1/2) (2*(theta:ℝ)*((cQ:ℝ)*scAlpha (k0:ℝ))) -
      min ((gamma:ℝ)*(1-(L.trial i).z)) ((cQ:ℝ)*scAlpha (k0:ℝ)*(1+(k0:ℝ))) at h
  rw [Hsite_eq] at h
  linarith only [h,chk,bill,mul_nonneg (show (0:ℝ) ≤ (gamma:ℝ) by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ gamma)) hj0]

theorem two_small_restore (L : D.Schedules hx) (i : Fin L.m)
    (full : (L.localPlan (L.site i)).Full) (hz0 : (fH:ℝ) ≤ (L.trial i).z)
    (hl : (L.trial i).left ≤ (y:ℝ)) (hr : (L.trial i).right ≤ (y:ℝ)) :
    siteCharge L L.sideCredit i + memberBill L i + componentFees L i + (gamma:ℝ)*(L.trial i).right/2 ≤ 0 := by
  obtain ⟨hl0,hr0⟩ := sc_cut L i
  obtain ⟨hx0,hb0,hbθ,hfz⟩ := L.valid i
  have hk : (k0:ℝ) ≤ (fH:ℝ) := by exact_mod_cast (by decide +kernel : k0 ≤ fH)
  have hE := sc_left_right L i
  have hinc := siteIncrement_le L i full
  have hY : componentFees L i ≤ siteY L L.sideCredit i := by
    have h := (L.localPlan _).incidencePay_floor hx (L.in_plan i)
    refine le_trans ?_ h
    unfold componentFees
    split <;> linarith only
  have yn : 0 ≤ (scYd:ℝ) := by exact_mod_cast (by decide +kernel : 0 ≤ scYd)
  have bn : 0 ≤ (Column.B:ℝ)/Column.v := div_nonneg Paths.Global.b_pos.le Paths.Global.v_pos.le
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
  have hm : memberBill L i + (gamma:ℝ)*(L.trial i).right/2 ≤ 2*(cQ:ℝ)*(chi:ℝ)*L.excess i := by
    have hφ : (0:ℝ) ≤ φ := by norm_num [φ]
    have hcc : (0:ℝ) ≤ (cQ:ℝ)*(chi:ℝ) := by
      exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ*chi)
    have hcoeff : (cQ:ℝ)*(chi:ℝ)*φ + (gamma:ℝ)/2 ≤ 2*(cQ:ℝ)*(chi:ℝ) := by
      rw [show φ = (Column.phi:ℝ) by norm_num [φ,Column.phi]]
      exact_mod_cast (by decide +kernel : cQ*chi*Column.phi+gamma/2 ≤ 2*cQ*chi)
    have hL := sc_bill_member (L.U i) (rfl : (L.trial i).left = _) hl0 hφ (phiBill_small_le hl0 hl)
    have hR := sc_bill_member (L.V i) (rfl : (L.trial i).right = _) hr0 hφ (phiBill_small_le hr0 hr)
    have hg : (0:ℝ) ≤ gamma := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ gamma)
    rw [memberBill,← sc_left_right L i]
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hL hR) hcc,
      mul_le_mul_of_nonneg_right hcoeff (add_nonneg hl0 hr0),mul_nonneg hg hl0]
  have hcq : (0:ℝ) ≤ (cQ:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ)
  have hb2 : (cQ:ℝ)*(α*(2 + 2*(L.trial i).z + 2*(L.trial i).b + L.excess i)) ≤
      (cQ:ℝ)*α*(2+2*(L.trial i).z+2*(theta:ℝ)+L.excess i) := by
    have := mul_le_mul_of_nonneg_left (show 2*(L.trial i).b ≤ 2*(theta:ℝ) by linarith)
      (mul_nonneg hcq hα0)
    nlinarith
  have hinc' := mul_le_mul_of_nonneg_left hinc hcq
  rw [siteCharge, allowance_eq_scAllow, sc_lowAllowance L i (hk.trans hz0)]
  linarith


end Reservations.Assembly
#print axioms Reservations.Assembly.medium_restore
#print axioms Reservations.Assembly.two_small_restore
