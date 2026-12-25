import Reservations.RegionalChoice
import Reservations.LedgerPayment
import Reservations.ChildPrice

/-!
# The exterior part of the head comparison on the Direct route

The head row of `Direct.Rows` is the draft's Proposition `head:sum` with the exterior score
`q_ext` replaced by `directScore`; its regional debit is
`directDebit = c_Q·candidateFee − extCost·directScore`. In the draft the corresponding amount
`c_Q Σ s_P A_P − c_* C q_ext` is paid by (ext:sum): the root surcharge and the regional prices
`Ψ_P` (the nonmixed price is `c_Q Φ(e)`, here `phiBill`), together with the child tolls. These
prices reappear in the head allowance of a remaining child as the term `Child.exterior`.

This file records three facts.

* `exterior_ge_bill`: the nonmixed regional price fits the exterior term of the head allowance,
  `χ·c_Q·Φ(e) ≤ Child.exterior e` for every excess `e ≥ 0` (the conversion to the head
  accounting; with `s_P ≤ χ s⁺(P)` this pays `s_P c_Q Φ(e_P)` at the child `P`).
* `cut_gap`: the unconditional fallback price `cutPrice` used by `debit_bound` exceeds `Φ` by
  exactly `(3 − φ)e` on `(0.02, y]`; it agrees with `Φ` from two on and is below it through
  `0.02`.
* `directDebit_le_paper`: the Direct debit is at most `c_Q·(paperTotal + 2·root fees)`, the
  draft's nonmixed regional bill, as soon as the Direct regional score dominates the nonmixed
  award on eligible regions with excess above `0.02` (`DirectCovers`). On all other regions this
  domination is proved here (`plain_le_regional`).
-/
noncomputable section

namespace Reservations.Exterior.Controls.Region
open Score

theorem phi_eq : ((Column.phi:ℚ):ℝ) = φ := by norm_num [Column.phi,φ]

theorem regionPrice_eq_curve (r e : ℝ) : regionPrice r e φ = Envelope.curve r e := by
  unfold regionPrice Score.scale Envelope.curve Envelope.factor
  rw [phi_eq]
  ring

theorem lateRate_eq (e : ℝ) : lateRate e = Envelope.variableRate e := by
  unfold lateRate thirdFactor Envelope.variableRate
  norm_num [cr,Column.CB,Column.CH]

theorem phiSmall_eq {e : ℝ} (h : e ≤ (Column.y:ℝ)) : Child.phiSmall e = phiBill e := by
  unfold Child.phiSmall phiBill earlyPrice s0
  rw [phi_eq]
  by_cases h1 : e ≤ 0.020
  · rw [ite_eq_left h1,ite_eq_left h1]
    ring
  · rw [ite_eq_right h1,ite_eq_right h1,ite_eq_left h]
    ring

theorem factor_nn {e : ℝ} (h0 : 0 ≤ e) (h2 : e ≤ 2) : 0 ≤ Envelope.factor e := by
  unfold Envelope.factor
  have hp : (0:ℝ) ≤ 1-((Column.phi:ℚ):ℝ) := by norm_num [Column.phi]
  apply div_nonneg _ (by linarith)
  exact mul_nonneg (by linarith) (by nlinarith)

theorem curve_anti {r s e : ℝ} (hrs : r ≤ s) (h0 : 0 ≤ e) (h2 : e ≤ 2) :
    Envelope.curve s e ≤ Envelope.curve r e := by
  unfold Envelope.curve
  nlinarith [factor_nn h0 h2]

/-- **Conversion to the head accounting.** The draft's nonmixed regional price, scaled by `χ`,
fits the exterior term of the head allowance of a remaining child at every excess. -/
theorem exterior_ge_bill {e : ℝ} (he : 0 ≤ e) :
    (Column.chi:ℝ)*(Column.cQ:ℝ)*phiBill e ≤ Child.exterior e := by
  have hchi : (0:ℝ) ≤ (Column.chi:ℝ) := by
    norm_num [Column.chi,Column.mu,Column.rho]
  have hcq : (Column.cQ:ℝ) ≤ (Column.cStar:ℝ) := by
    norm_num [Column.cStar,Column.cQ,Column.mu,Column.rho,Column.gamma,Column.J,Column.t,
      Column.p]
  have hb := bill_nn he
  have hy : (0.020:ℝ) < (Column.y:ℝ) := by norm_num [Column.y]
  unfold Child.exterior
  by_cases h1 : e ≤ (Column.y:ℝ)
  · rw [ite_eq_left h1,phiSmall_eq h1]
    have extra : (0:ℝ) ≤ (if 0.24 < e then 0.0339*(2+e) else 0) := by
      split <;> [linarith; exact le_rfl]
    have hm : (Column.chi:ℝ)*(Column.cQ:ℝ)*phiBill e ≤
        (Column.chi:ℝ)*(Column.cStar:ℝ)*phiBill e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcq hchi) hb
    have hs : (0:ℝ) ≤ (Column.cStar:ℝ)*(Column.chi:ℝ) :=
      mul_nonneg ((by norm_num [Column.cQ] : (0:ℝ) ≤ (Column.cQ:ℝ)).trans hcq) hchi
    nlinarith [mul_nonneg hs extra]
  · rw [ite_eq_right h1]
    have hlo : (0.020:ℝ) < e := hy.trans (lt_of_not_ge h1)
    by_cases h2 : e < 0.4
    · rw [ite_eq_left h2]
      have hb' : phiBill e = max (φ*e) (Envelope.curve (Column.rH:ℝ) e) := by
        unfold phiBill
        rw [ite_eq_right (not_le.mpr hlo),ite_eq_right h1,ite_eq_left (by linarith),regionPrice_eq_curve]
      have hc := curve_anti (r := (Column.r0:ℝ)) (s := (Column.rH:ℝ)) (e := e)
        (by norm_num [Column.r0,Column.rH]) he (by linarith)
      have hmax : phiBill e ≤ Child.phiBase (Column.r0:ℝ) e := by
        rw [hb',Child.phiBase,phi_eq]
        exact max_le_max le_rfl hc
      have hpos : (0:ℝ) ≤ Child.phiBase (Column.r0:ℝ) e := hb.trans hmax
      have h3 := mul_le_mul_of_nonneg_left hmax
        (mul_nonneg hchi ((by norm_num [Column.cQ] : (0:ℝ) ≤ (Column.cQ:ℝ))))
      have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcq hchi) hpos
      nlinarith [h3,h4]
    · rw [ite_eq_right h2]
      have h04 : (0.4:ℝ) ≤ e := le_of_not_gt h2
      have heq : phiBill e = Child.phiHigh e := by
        unfold phiBill Child.phiHigh Child.phiBase
        rw [ite_eq_right (not_le.mpr hlo),ite_eq_right h1,phi_eq]
        by_cases h3 : e ≤ 1
        · rw [ite_eq_left h3,ite_eq_left h3,regionPrice_eq_curve]
        · rw [ite_eq_right h3,ite_eq_right h3]
          by_cases h4 : e < 2
          · rw [ite_eq_left h4,ite_eq_left h4,regionPrice_eq_curve,lateRate_eq]
          · rw [ite_eq_right h4,ite_eq_right h4]
      rw [heq]
      exact le_of_eq (by ring)

/-- **The gap of the fallback price.** On `(0.02, y]` the cut price used by the unconditional
Direct debit exceeds the draft's nonmixed price `Φ(e) = φ e` by exactly `(3 − φ) e`. -/
theorem cut_gap {e : ℝ} (h1 : 0.02 < e) (h2 : e ≤ (Column.y:ℝ)) :
    Trees.RegionList.cutPrice e = phiBill e + (3-φ)*e := by
  have hy : (Column.y:ℝ) ≤ 1 := by norm_num [Column.y]
  unfold Trees.RegionList.cutPrice phiBill
  rw [ite_eq_right (not_le.mpr h1),ite_eq_right (not_le.mpr (by norm_num at h1 ⊢; linarith)),ite_eq_left h2,
    min_eq_left (by linarith)]
  ring

/-- Through `0.02` the cut price is at most the nonmixed price. -/
theorem cut_le_bill {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 0.02) :
    Trees.RegionList.cutPrice e ≤ phiBill e := by
  unfold Trees.RegionList.cutPrice
  rw [ite_eq_left h1]
  exact bill_half h0 (by norm_num at h1 ⊢; linarith)

/-- From two on the cut price equals the nonmixed price. -/
theorem cut_eq_bill {e : ℝ} (h : 2 ≤ e) : Trees.RegionList.cutPrice e = phiBill e := by
  unfold Trees.RegionList.cutPrice
  rw [ite_eq_right (by norm_num; linarith),bill_full h,min_eq_right (by linarith)]


theorem lateRate_ge {e : ℝ} (h1 : 1 < e) (h2 : e < 2) : (Column.rB:ℝ) ≤ lateRate e := by
  unfold lateRate thirdFactor
  have hc : (1:ℝ) ≤ cr .high/cr .low := by norm_num [cr]
  have hq : (0:ℝ) ≤ (cr .high/cr .low - 1)*(2-e) := mul_nonneg (by linarith) (by linarith)
  have hb : (0:ℝ) ≤ (Column.rB:ℝ) := by norm_num [Column.rB]
  nlinarith

/-- **The gap of the fallback price above `y`.** On `(y, 2)` the cut price exceeds the nonmixed
price by at least `(2 − e)/4`. -/
theorem cut_gap_high {e : ℝ} (h1 : (Column.y:ℝ) < e) (h2 : e < 2) :
    phiBill e + (2-e)/4 ≤ Trees.RegionList.cutPrice e := by
  have hy : (0.020:ℝ) < e := lt_trans (by norm_num [Column.y]) h1
  have hy' : (0.28:ℝ) < e := lt_trans (by norm_num [Column.y]) h1
  have hphi : (0:ℝ) < 1-((Column.phi:ℚ):ℝ) := by norm_num [Column.phi]
  have hphi' : φ = ((Column.phi:ℚ):ℝ) := phi_eq.symm
  have hc2 : ¬ e ≤ (0.02:ℝ) := by norm_num at hy ⊢; linarith
  have hc3 : ¬ e ≤ (0.020:ℝ) := not_le.mpr hy
  unfold Trees.RegionList.cutPrice phiBill
  rw [ite_eq_right hc2,ite_eq_right hc3,ite_eq_right (not_le.mpr h1)]
  by_cases h3 : e ≤ 1
  · rw [ite_eq_left h3,min_eq_left (by linarith),regionPrice_eq_curve]
    apply add_le_of_le_sub_right
    apply max_le
    · rw [hphi']
      norm_num [Column.phi]
      linarith
    · unfold Envelope.curve Envelope.factor
      have h4 : (0:ℝ) < 4+e := by linarith
      rw [show (3*e - (2-e)/4 : ℝ) = 2+e - (2*(1-e) + (2-e)/4) by ring]
      apply sub_le_sub_left
      rw [mul_div_assoc', le_div_iff₀ h4]
      norm_num [Column.rH,Column.phi]
      nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr hy'.le)]
  · rw [ite_eq_right h3,ite_eq_left h2,min_eq_right (by linarith),regionPrice_eq_curve]
    have h1' : 1 < e := lt_of_not_ge h3
    have hr := lateRate_ge h1' h2
    apply add_le_of_le_sub_right
    apply max_le
    · rw [hphi']
      norm_num [Column.phi]
      linarith
    · unfold Envelope.curve
      have hf : (2-e)/4 ≤ (Column.rB:ℝ)*Envelope.factor e := by
        unfold Envelope.factor
        have h4 : (0:ℝ) < 4+e := by linarith
        rw [mul_div_assoc',le_div_iff₀ h4]
        norm_num [Column.rB,Column.phi]
        nlinarith [mul_nonneg (sub_nonneg.mpr h2.le) (sub_nonneg.mpr h1'.le)]
      have hfn := factor_nn (by linarith : (0:ℝ) ≤ e) h2.le
      nlinarith [mul_le_mul_of_nonneg_right hr hfn]

end Reservations.Exterior.Controls.Region

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Controls.Region
open scoped Classical
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

/-- Eligible regions whose excess lies above `0.02`: the only regions where the Direct score
may fall short of the draft's nonmixed award. -/
def Intermediate (R : Region d) : Prop := eligibleRegion R ∧ 0.02 < Grid.excess x R.P

/-- The single regional estimate under which the Direct route pays its exterior debit at the
draft's nonmixed prices: the Direct score dominates the nonmixed award on intermediate regions. -/
def DirectCovers : Prop := ∀ R : Region d, Intermediate R → H.plainAward R ≤ H.regionalScore R

include hx in
theorem toll_nonneg (R : Region d) (h : eligibleRegion R) : 0 ≤ H.childToll false R := by
  rw [← H.scheduled_toll R h false]
  exact Stage.toll_nn H.regionList hx (H.scheduled_eligible R h) false

theorem regional_nonneg (R : Region d) : 0 ≤ H.regionalScore R := le_max_left _ _

theorem award_le_regional (R : Region d) : H.awardByPrice R ≤ H.regionalScore R :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem test_le_regional (R : Region d) : H.regionList.test R.P ≤ H.regionalScore R :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem rates_le : (Column.cQ:ℝ)/(Column.extCost:ℝ) ≤ 2/9*0.178 := by
  have hext : (0:ℝ) < (Column.extCost:ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) < Column.extCost)
  have hprice : (4500:ℝ)*(Column.cQ:ℝ) ≤ 178*(Column.extCost:ℝ) := by
    exact_mod_cast (by decide +kernel : (4500:ℚ)*Column.cQ ≤ 178*Column.extCost)
  rw [div_le_iff₀ hext]
  linarith

/-- **Automatic domination.** Off the intermediate regions the Direct score already dominates
the nonmixed award: ineligible regions have no award, and through excess `0.02` the cut price
is below the nonmixed price, so the award by price is larger. -/
theorem plain_le_regional (R : Region d) (h : ¬ Intermediate R) :
    H.plainAward R ≤ H.regionalScore R := by
  have hn := H.regional_nonneg R
  by_cases he : eligibleRegion R
  · have hsmall : Grid.excess x R.P ≤ 0.02 := by
      by_contra h'
      exact h ⟨he,lt_of_not_ge h'⟩
    have hu : R.P ≠ univ := fun eq => he.1 (eq.symm ▸ mem_univ _)
    have h0 : 0 ≤ Grid.excess x R.P := by
      rw [Grid.excess,ite_eq_right hu]
      exact sub_nonneg.mpr (hx.2.2 _ R.upper.nonempty hu)
    have hroot : Grid.rootFee (Fin.last n) R.P = 0 := by
      unfold Grid.rootFee
      exact ite_eq_right fun hv => he.1 hv.1
    have hcut := cut_le_bill h0 hsmall
    have htoll := H.toll_nonneg (hx := hx) R he
    have hp : 0 < R.price := d.positive _
    have hk := rates_le
    have hk0 : (0:ℝ) ≤ (Column.cQ:ℝ)/(Column.extCost:ℝ) := by
      apply div_nonneg <;> norm_num [Column.cQ,Column.extCost,Column.cStar,Column.C,Column.mu,
        Column.rho,Column.gamma,Column.J,Column.t,Column.p]
    have ha := H.award_le_regional R
    unfold awardByPrice at ha
    rw [hroot] at ha
    rw [plainAward,ite_eq_left he]
    set F := (H.localPlan R).componentFee
    set e := Grid.excess x R.P
    by_cases hF : F - phiBill e - H.childToll false R ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.le hk0) hF).trans hn
    · push Not at hF
      have h1 : R.price*((Column.cQ:ℝ)/(Column.extCost:ℝ))*(F - phiBill e - H.childToll false R) ≤
          R.price*(2/9*0.178)*(F - phiBill e - H.childToll false R) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hp.le) hF.le
      have h2 : R.price*(2/9*0.178)*(F - phiBill e - H.childToll false R) ≤
          R.price*(2/9*0.178)*(F - Exterior.Trees.RegionList.cutPrice e) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : 2*R.price/9*(0.178*(F-(Exterior.Trees.RegionList.cutPrice e+1.005*0))) =
          R.price*(2/9*0.178)*(F - Exterior.Trees.RegionList.cutPrice e) := by ring
      linarith
  · rw [plainAward,ite_eq_right he]
    exact hn

/-- **The Direct debit at the draft's nonmixed prices.** Under `DirectCovers` the regional debit
of the Direct route is at most the nonmixed regional bill of the draft with the root surcharge. -/
theorem directDebit_le_paper (hcov : H.DirectCovers) :
    H.directDebit ≤ (Column.cQ:ℝ)*(H.paperTotal +
      2*∑ R : Region d, R.price*Grid.rootFee (Fin.last n) R.P) := by
  have hext : (0:ℝ) ≤ (Column.extCost:ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.extCost)
  rw [directDebit,paperTotal,mul_sum,mul_add,mul_sum,mul_sum]
  rw [← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  have hl := H.ledger_local R
  have hd : H.plainAward R ≤ H.regionalScore R := by
    by_cases hi : Intermediate R
    · exact hcov R hi
    · exact H.plain_le_regional (hx := hx) R hi
  unfold localDebit
  nlinarith [mul_le_mul_of_nonneg_left hd hext]

/-- The same bound with the root surcharge summed over the grid (`sum_rootFee`). -/
theorem directDebit_le_paper_total (hc : IsMetric c) (hcov : H.DirectCovers) :
    H.directDebit ≤ (Column.cQ:ℝ)*(H.paperTotal +
      2*Grid.chargeTotal hc d.u (Grid.roots c (Fin.last n))) := by
  have hq : (0:ℝ) ≤ (Column.cQ:ℝ) := by norm_num [Column.cQ]
  have hr := Grid.sum_rootFee hc (Fin.last n) d
  refine (H.directDebit_le_paper hcov).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) hq

/-- **The Direct debit with its exact deficit.** Without any hypothesis, the regional debit of
the Direct route exceeds the draft's nonmixed regional bill by at most `extCost` times the total
deficit of the Direct score against the nonmixed award, and that deficit lives on intermediate
regions only. -/
theorem directDebit_le_paper_plus :
    H.directDebit ≤ (Column.cQ:ℝ)*(H.paperTotal +
      2*∑ R : Region d, R.price*Grid.rootFee (Fin.last n) R.P) +
      (Column.extCost:ℝ)*∑ R ∈ univ.filter (fun R : Region d => Intermediate R),
        max 0 (H.plainAward R - H.regionalScore R) := by
  have hext : (0:ℝ) ≤ (Column.extCost:ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.extCost)
  rw [directDebit,paperTotal,mul_sum,mul_add,mul_sum,mul_sum,sum_filter,mul_sum]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  have hl := H.ledger_local R
  have hd : H.plainAward R - H.regionalScore R ≤
      (if Intermediate R then max 0 (H.plainAward R - H.regionalScore R) else 0) := by
    by_cases hi : Intermediate R
    · rw [ite_eq_left hi]
      exact le_max_right _ _
    · rw [ite_eq_right hi]
      linarith [H.plain_le_regional (hx := hx) R hi]
  unfold localDebit
  nlinarith [mul_le_mul_of_nonneg_left hd hext]

include hx in
/-- **Conversion at a region.** With `s_P = birth ≤ χ·arrival`, the nonmixed regional price of a
proper region is paid by the exterior term of the head allowance at its cell. -/
theorem region_exterior_le (hc : IsMetric c) (R : Region d) (hu : R.P ≠ univ) :
    R.price*((Column.cQ:ℝ)*phiBill (Grid.excess x R.P)) ≤
      Grid.arrival hc d.u R.P * Child.exterior (Grid.excess x R.P) := by
  obtain ⟨hm,hb⟩ := Grid.region_birth hc R hu
  have hs := Grid.shift_ok d
  obtain ⟨ha,_,hsk,_⟩ := Grid.prices_nn hc hs hm
  have hbp := Grid.birth_price hc hs hm
  have h0 : 0 ≤ Grid.excess x R.P := by
    rw [Grid.excess,ite_eq_right hu]
    exact sub_nonneg.mpr (hx.2.2 _ R.upper.nonempty hu)
  have hbill := bill_nn h0
  have hq : (0:ℝ) ≤ (Column.cQ:ℝ) := by norm_num [Column.cQ]
  have hchi : (0:ℝ) ≤ 1-(Column.chi:ℝ) := by norm_num [Column.chi,Column.mu,Column.rho]
  have hconv := exterior_ge_bill h0
  have hle : R.price ≤ (Column.chi:ℝ)*Grid.arrival hc d.u R.P := by
    rw [← hb,hbp]
    nlinarith [mul_nonneg hchi hsk]
  have hp : 0 ≤ (Column.cQ:ℝ)*phiBill (Grid.excess x R.P) := mul_nonneg hq hbill
  calc R.price*((Column.cQ:ℝ)*phiBill (Grid.excess x R.P))
      ≤ (Column.chi:ℝ)*Grid.arrival hc d.u R.P*((Column.cQ:ℝ)*phiBill (Grid.excess x R.P)) :=
        mul_le_mul_of_nonneg_right hle hp
    _ = Grid.arrival hc d.u R.P*((Column.chi:ℝ)*(Column.cQ:ℝ)*phiBill (Grid.excess x R.P)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hconv ha

/-- **Any dominating score pays the debit at the draft's nonmixed prices.** If per-region
scores `f` dominate the nonmixed award, the debit with exterior score `∑ f` is at most the draft's
nonmixed regional bill with the root surcharge. This covers the nonmixed score (`f = plainAward`,
priced under `NeededTest`), the Direct score under `DirectCovers`, and their regionwise maximum. -/
theorem debit_le_of_dominates (f : Region d → ℝ) (hf : ∀ R, H.plainAward R ≤ f R) :
    (Column.cQ:ℝ)*H.candidateFee - (Column.extCost:ℝ)*∑ R, f R ≤
      (Column.cQ:ℝ)*(H.paperTotal + 2*∑ R : Region d, R.price*Grid.rootFee (Fin.last n) R.P) := by
  have hext : (0:ℝ) ≤ (Column.extCost:ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.extCost)
  rw [candidateFee,paperTotal,mul_sum,mul_sum,mul_add,mul_sum,mul_sum,← sum_sub_distrib,
    mul_sum,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  have hl := H.ledger_local R
  nlinarith [mul_le_mul_of_nonneg_left (hf R) hext]

/-- The Direct debit is the case `f = regionalScore`. -/
theorem directDebit_eq_dominated : H.directDebit =
    (Column.cQ:ℝ)*H.candidateFee - (Column.extCost:ℝ)*∑ R, H.regionalScore R := by
  rw [debit_eq,directScore]

/-- A sufficient form of `DirectCovers`: the direct child test alone dominates the nonmixed award
on intermediate regions. -/
theorem covers_of_test (h : ∀ R : Region d, Intermediate R → H.plainAward R ≤ H.regionList.test R.P) :
    H.DirectCovers := fun R hi => (h R hi).trans (H.test_le_regional R)

end Reservations.Bands.Schedules
