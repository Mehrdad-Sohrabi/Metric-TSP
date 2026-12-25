import Reservations.PhysicalPayoff

/-!
# Returning to actual cost units

For the scheduled tariff the scalar benchmark times the regional price
is at most the expected physical credit plus the common allowance. The
normalization is valid separately for each eligible candidate.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 4000
variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    (d : Candidate c x) (hx : x ∈ subtourLP (n+1)) (hs : 0 < d.s)
    (L : RegionList c x D) (hprice : L.price (d.P.image Fin.castSucc) = d.s)
    (hr : L.ρ = ρ)

theorem map_deficit (P U : Shore n) (T : Sample n) :
    deficit (core T) (P.image Fin.castSucc \ U.image Fin.castSucc) =
    deficit T.val (P \ U) := by
  rw [← image_sdiff _ _ (Fin.castSucc_injective n),deficit,deficit,
    core_count,card_image_of_injective _ (Fin.castSucc_injective n)]

include hprice hr in
theorem seventh (T : Sample n) (H J : ℝ) :
    let Q := d.P.image Fin.castSucc
    let U := d.U.image Fin.castSucc
    earned (L.fullA T hx lam_nn Q U) (L.fullB T hx lam_nn Q U) H J =
      d.s * achieved d hx hs H J T := by
  intro Q U
  unfold fullA fullB
  rw [hprice,hr,physical_A c hx hs,physical_B c hx hs]
  rw [map_deficit]
  have he : (inner Q U ∩ core T).card = times (inner d.P d.U) T := cross_count _ _ _
  rw [he]
  change earned (d.s * _) (d.s * _) H J = d.s * earned _ _ H J
  unfold earned Panel.weight Candidate.b sampledCross Q U
  ring

include hprice hr in
theorem ninth_credit (T : Sample n) :
    let Q := d.P.image Fin.castSucc
    let U := d.U.image Fin.castSucc
    L.full9 T Q U = 9*d.s*Score.z9 (1-d.b) ρ (deficit T.val (d.P \ d.U)) := by
  intro Q U
  rw [full9,internal9,hprice,hr,map_deficit,z9]
  have he : Panel.weight x Q U = 1-d.b := rfl
  have h (v : ℝ) : max 0 (d.s*v) = d.s * max 0 v := by rw [mul_max_of_nonneg _ _ d.base,mul_zero]
  rw [he,h]
  ring

def vacancy (x : Vec (n+1)) (D : Finset (Shore (n+1))) (Q U : Shore (n+1)) :=
  trialAt x D Λ Q U 1

def repeatRisk (x : Vec (n+1)) (D : Finset (Shore (n+1))) (Q U : Shore (n+1)) :=
  trialAt x D Λ Q U 2

include hprice hr in
theorem particular_credit {mix : Bool} {e : ℝ} (a : Admissible mix e)
    (hb : 0 < d.b) (T : Sample n) :
    let Q := d.P.image Fin.castSucc
    let U := d.U.image Fin.castSucc
    let π := vacancy x D Q U
    let ζ := repeatRisk x D Q U
    let r := menu mix d.b e
    L.credit hx lam_nn δ T Q U (r.S d.b) (r.K d.b) r.t =
      (1-δ)*limit mix d.b e*d.s*Score.z9 (1-d.b) ρ (deficit T.val (d.P \ d.U)) +
      δ/7*d.s*achieved d hx hs (r.H d.b π) (r.H d.b ζ) T := by
  intro Q U π ζ r
  obtain ⟨ht,ht'⟩ := menu_open mix e hb d.exterior
  have h := L.credit_formula hx lam_nn δ T Q U r ht ht'
  change L.credit hx lam_nn δ T Q U (r.S d.b) (r.K d.b) r.t =
    (1-δ)/9 * (L.full9 T Q U * (Score.psi d.b r.β + r.γ*d.b)) + δ/7 *
    earned (L.fullA T hx lam_nn Q U) (L.fullB T hx lam_nn Q U)
      (r.H d.b π) (r.H d.b ζ) at h
  obtain ⟨he,hg,_⟩ := fields mix d.b e a.1
  have h1 : Score.psi d.b r.β + r.γ*d.b = limit mix d.b e := by
    unfold r limit
    rw [he,hg]
  rw [h,h1,seventh d hx hs L hprice hr,ninth_credit d L hprice hr T]
  ring

include hprice hr in
include hx in
theorem cover_allowance {mix : Bool} {e : ℝ} (a : Admissible mix e) (hb : 0 < d.b) :
    δ/7*d.s*(Λ*missingX d.P d.U x c d.s*(1-d.b+ρ)*Score.psi d.b e) ≤
    L.allowance Λ δ (d.P.image Fin.castSucc) (d.U.image Fin.castSucc) := by
  have h0 : 0 ≤ missingX d.P d.U x c d.s := Lottery.missing_nn _ hx
  have h1 : 0 ≤ 1-d.b+ρ := add_nonneg (sub_nonneg.mpr d.exterior) grid_nn
  have h2 : Score.psi d.b e ≤ 1.16-d.b/2 := by
    unfold Score.psi
    linarith only [hb,mul_le_mul_of_nonneg_right (admissible_rate a).1 hb.le]
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ δ/7*d.s*(Λ*missingX d.P d.U x c d.s*(1-d.b+ρ))
    by
      exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num [δ]) (by norm_num)) d.base)
        (mul_nonneg (mul_nonneg lam_nn h0) h1))
  rw [allowance,RegionList.absent,RegionList.interval,hprice,hr]
  change _ ≤ δ*Λ*d.s*missingX d.P d.U x c d.s/7*((1.16-d.b/2)*(1-d.b+ρ))
  linarith only [h3]

include hprice hr in
theorem actual_credit (ν : TreeDist n (internal x)) (hp : 0 < ν.probEvent (InducesTreeOn d.P))
    {mix : Bool} {e : ℝ} (a : Admissible mix e) (hb : 0 < d.b) :
    let Q := d.P.image Fin.castSucc
    let U := d.U.image Fin.castSucc
    let r := menu mix d.b e
    let q := onRegion ν d.P hp
    d.s * childMean d hx hs ν hp mix e (vacancy x D Q U) (repeatRisk x D Q U) ≤
      q.avg (fun T => L.credit hx lam_nn δ T Q U (r.S d.b) (r.K d.b) r.t)
        + L.allowance Λ δ Q U := by
  intro Q U r q
  let π := vacancy x D Q U
  let ζ := repeatRisk x D Q U
  let D7 := achieved d hx hs (r.H d.b π) (r.H d.b ζ)
  let D9 := fun T : Sample n => Score.z9 (1-d.b) ρ (deficit T.val (d.P \ d.U))
  have h : q.avg (fun T => L.credit hx lam_nn δ T Q U (r.S d.b) (r.K d.b) r.t) =
      (1-δ)*limit mix d.b e*d.s*q.avg D9 + δ/7*d.s*q.avg D7 := by
    rw [← q.avg_smul _ D9,← q.avg_smul _ D7,← q.avg_add]
    exact congrArg q.avg (funext (fun T => particular_credit d hx hs L hprice hr a hb T))
  rw [h]
  change d.s*((1-δ)*limit mix d.b e*q.avg D9 +
    δ/7*(q.avg D7+Λ*missingX d.P d.U x c d.s*(1-d.b+ρ)*Score.psi d.b e)) ≤ _
  linarith only [cover_allowance d hx L hprice hr a hb]

end Reservations.Exterior.Controls.Region
