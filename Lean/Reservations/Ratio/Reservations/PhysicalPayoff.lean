import Reservations.PhysicalHigh

/-!
# The actual normalized benchmark satisfies the child inequalities

This combines both price regimes, the sole-crossing constraint, the
Bernoulli law for the repair count, and the increase of the internal
edge marginals. No comparison with a hypothetical child score is needed.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

theorem menu_open (mix : Bool) {z : ℝ} (e : ℝ) (hz : 0 < z) (hz' : z ≤ 1) :
    0 < (menu mix z e).t ∧ (menu mix z e).t < 1 := by
  cases mix <;> simp only [menu,Bool.false_eq_true,ite_true,ite_false,mixedPlan,plainPlan] <;>
    split_ifs <;> simp only [rampRow,flatRow,lastRow,plainRow,mixedRow] <;>
    constructor <;> linarith

theorem menu_pay {mix : Bool} {e z π ζ : ℝ} (a : Admissible mix e)
    (hz : 0 < z) (hz' : z ≤ 1) (ch : Chances z Λ π ζ) :
    0 ≤ (menu mix z e).H z π ∧ 0 ≤ (menu mix z e).H z ζ := by
  let r := menu mix z e
  have h : 0 ≤ firstSlope z r.β r.γ r.t r.w ∧
      firstSlope z r.β r.γ r.t r.w ≤ upperSlope z r.β r.t r.w := by
    rcases le_total z 0.934 with h|h
    · have hh : Priced z Λ ρ r.β r.γ r.t r.w π ζ r.u r.v r.c := plan_valid a hz h ch
      exact ⟨hh.first,hh.diff⟩
    · obtain ⟨hl,hl',hr,_⟩ := parameter_bounds
      obtain ⟨h1,h2,_⟩ := strong_fields mix z e h a.1 a.2
      obtain ⟨h3,h4,_⟩ := fields mix z e a.1
      unfold r
      rw [h2,h3,h4]
      have hh := price_strong h1 h hz' hr hl hl' ch
      exact ⟨hh.first,hh.diff⟩
  have ht : Λ*z ≤ 1 :=
    (mul_le_mul_of_nonneg_left hz' lam_nn).trans (by linarith only [parameter_bounds.2.1])
  have h1 := (menu_open mix e hz hz').2
  have pos (x : ℝ) (hx : x ≤ 1) : 0 ≤ r.H z x := by
    unfold Tariff.H pay Single.payment
    have hu : 0 ≤ upperSlope z r.β r.t r.w := h.1.trans h.2
    have hm : max 0 (r.t-x) ≤ 1-x :=
      max_le (sub_nonneg.mpr hx) (by linarith only [show r.t < 1 from h1])
    exact sub_nonneg.mpr (mul_le_mul (sub_le_self _ h.1) hm (le_max_left _ _) hu)
  exact ⟨pos π (by linarith only [ch.short,ch.z0,ht]),
    pos ζ (by linarith only [ch.short,ch.pi0,ht])⟩

variable {n : ℕ} {x c : Vec (n+1)} (d : Candidate c x) (hx : x ∈ subtourLP (n+1))
    (hs : 0 < d.s) (ν : TreeDist n (internal x)) (hp : 0 < ν.probEvent (InducesTreeOn d.P))

def childMean (mix : Bool) (e π ζ : ℝ) :=
  let r := menu mix d.b e
  benchmark (onRegion ν d.P hp) (1-d.b) ρ δ (limit mix d.b e) (Score.psi d.b e)
    (Λ*missingX d.P d.U x c d.s) (fun T => deficit T.val (d.P \ d.U))
    (achieved d hx hs (r.H d.b π) (r.H d.b ζ))

theorem childMean_nn {mix : Bool} {e π ζ : ℝ} (a : Admissible mix e)
    (hb : 0 < d.b) (ch : Chances d.b Λ π ζ) :
    0 ≤ childMean d hx hs ν hp mix e π ζ := by
  let r := menu mix d.b e
  let q := onRegion ν d.P hp
  have hb' : d.b ≤ 1 := d.exterior
  have hw : 0 ≤ 1-d.b := sub_nonneg.mpr hb'
  have hp' := bar_pos a hb hb'
  have hψ : 0 ≤ Score.psi d.b e := by
    unfold Score.psi
    linarith only [mul_le_mul (admissible_rate a).2 hb' hb.le (by norm_num)]
  have hn : 0 ≤ Λ*missingX d.P d.U x c d.s := mul_nonneg lam_nn (Lottery.missing_nn _ hx)
  obtain ⟨p,j⟩ := menu_pay a hb hb' ch
  have h0 : 0 ≤ q.avg (fun T => z9 (1-d.b) ρ (deficit T.val (d.P \ d.U))) :=
    sum_nonneg fun T _ => mul_nonneg (q.nonneg _)
      (div_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) (by norm_num))
  have h1 : 0 ≤ q.avg (achieved d hx hs (r.H d.b π) (r.H d.b ζ)) := by
    refine sum_nonneg fun T _ => mul_nonneg (q.nonneg _) ?_
    exact earned_nonnegative _ hw (sigma_pos d hs T).1 p j
  obtain ⟨_,_,_,_,hd,hd',_⟩ := parameter_bounds
  exact add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hd') hp') h0)
    (mul_nonneg (div_nonneg hd (by norm_num))
      (add_nonneg h1 (mul_nonneg (mul_nonneg hn (add_nonneg hw grid_nn)) hψ)))

theorem childMean_price (hν : IsMaxEntropyLimit ν) (he : excess x d.P < 2)
    (hu : excess x d.U ≤ (Column.y:ℝ)) {mix : Bool} {e π ζ : ℝ} (a : Admissible mix e)
    (hb : 0 < d.b) (ch : Chances d.b Λ π ζ) :
    Payoff mix e d.b (increase d ν) (childMean d hx hs ν hp mix e π ζ) := by
  let q := onRegion ν d.P hp
  let g := physicalDraw c hx hs (d.P.image Fin.castSucc) (d.U.image Fin.castSucc)
  let k := fun T : Sample n => deficit T.val (d.P \ d.U)
  let I := times (inner d.P d.U)
  let σ := fun T => selectedPremium c d.s (sampledCross d.P d.U T)
  let Δ := Λ*missingX d.P d.U x c d.s
  let r := menu mix d.b e
  by_cases h : d.b ≤ 0.934
  · obtain ⟨hk,hm⟩ := Conditioned.repairs_law d.P ν hν d.U d.right hp
    have hmean : q.avg (fun t => (k t:ℝ)) = 1-d.b+increase d ν :=
      hm.trans (repair_mean hx ν hν d.P d.U d.sub d.right he).2.2
    have hi (T : Sample n) (ht : q.mass T ≠ 0) (hI : I T = 1) : k T = 0 := by
      have ht' : InducesTreeOn d.P T.val := by
        by_contra h'
        exact ht (by simp [q,onRegion,h'])
      have hh := crossing_count ht' d.sub d.left d.right
      unfold I times at hI
      rw [inter_comm] at hI
      unfold k
      omega
    have hΔ : 0 ≤ Δ := mul_nonneg lam_nn (Lottery.missing_nn _ hx)
    exact low_payoff a hb h ch q g k hk hmean I σ
      (fun T _ => (sigma_pos d hs T).1) (fun T _ => (sigma_pos d hs T).2) hi
      (premium_income d hx hs ν hν hp) hΔ (mass_cap d hx hs)
  · obtain ⟨hH,hJ⟩ := menu_pay a hb d.exterior ch
    have h1 := high_payoff d ν hx hν hp he (approved d.P d.U c d.s)
      (filter_subset _ _) (labelPremium c d.s) a (lt_of_not_ge h) ch
      (achieved d hx hs (r.H d.b π) (r.H d.b ζ))
      (fun T _ => exact_high d hx hs ν (lt_of_not_ge h) hu hH hJ T)
    rw [← excluded_eq] at h1
    exact h1

end Reservations.Exterior.Controls.Region
