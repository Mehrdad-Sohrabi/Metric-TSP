import Reservations.PaperTypeZero
import Reservations.PaperGainsB

/-!
# Selective comparison in §13 with separate gains for each designation

The averaged collapse may be used before the two final transfers.
The rule family includes the optional witness trials.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1400000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A]

structure SelectiveScan (D : System I J A) (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  nonnegative : ∀ ω, 0 ≤ w ω
  unit : ∑ ω, w ω = 1
  tests : Ω → PaperTests J A
  descent : ∀ ω, D.DescentA (tests ω)
  agreements : ∀ ω, D.ZeroTests (tests ω)
  sound : ∀ ω, D.SoundRule (D.paperRule (tests ω))

namespace SelectiveScan
variable {D : System I J A} [Fintype Ω] [Fintype J] (M : D.SelectiveScan Ω)

def loss (j : J) := ∑ ω, M.w ω * D.collapseR (D.paperRule (M.tests ω)) j

def gain (j : J) (b : Bool) := ∑ ω, M.w ω * D.gainRb (D.paperRule (M.tests ω)) j b

theorem loss_nonneg (j : J) : 0 ≤ M.loss j := by
  refine sum_nonneg fun ω _ => mul_nonneg (M.nonnegative _) (mul_nonneg (by norm_num) ?_)
  apply div_nonneg _ samples_pos.le
  rw [← D.E_const 0 0]
  exact D.ev_mono 0 (fun _ => fair) _ fun x =>
    mul_nonneg (miss_bounds _ _).1 (sum_nonneg fun _ _ => ind_nonneg _)

theorem loss_bound (hh : D.Distinct) (g : D.Regular) (j : J) {a : Rates}
    (hc : D.Calibrated j a) : M.loss j ≤ (a.c:ℝ) := by
  have h (ω) : D.collapseR (D.paperRule (M.tests ω)) j ≤ (a.c:ℝ) := by
    let P := M.descent ω
    rw [hc.reserve]
    split
    next hd =>
      obtain ⟨i,k,l,b,d,e,hk,hl,h₁,h₂⟩ := hd
      exact (D.double_collapseM P.toDescentM _ P.hopp hk hl h₁ h₂).le
    by_cases hr : D.Represented (D.mark j)
    · obtain ⟨i,k,b,c,hk,ha⟩ := hr
      exact D.single_collapseM hh g.complete P.toDescentM _ P.hopp hk ha
    exact D.type0_collapseP hh g.complete _ P.hR j hr
  calc M.loss j ≤ ∑ ω, M.w ω * (a.c:ℝ) := sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (h ω) (M.nonnegative ω)
    _ = (a.c:ℝ) := by rw [← sum_mul,M.unit,one_mul]

theorem zero_nonneg (hh : D.Distinct) (g : D.Regular) {j : J}
    (hu : ¬D.Represented (D.mark j)) (b : Bool) : 0 ≤ M.gain j b :=
  sum_nonneg fun ω _ => mul_nonneg (M.nonnegative _) (D.type0_gain hh g.complete _
    (M.agreements ω) hu b)

theorem upper (j : J) (b : Bool) : 1/2 + (2*M.loss j + M.gain j b)/12 ≤ 7/12 := by
  have pos (ω) : 0 ≤ D.pickedR (D.paperRule (M.tests ω)) j b := by
    apply div_nonneg _ samples_pos.le
    rw [← D.E_const 0 0]
    exact D.ev_mono 0 (fun _ => fair) _ fun x => sum_nonneg fun _ _ => ind_nonneg _
  have h : 2*M.loss j + M.gain j b ≤ ∑ ω, M.w ω := by
    rw [loss,gain,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro ω _
    unfold gainRb
    linarith only [mul_nonneg (M.nonnegative ω) (pos ω)]
  rw [M.unit] at h
  linarith only [h]

structure Allow (j : J) (a : Rates) (e k : ℝ) : Prop where
  nonnegative : 0 ≤ e
  collapse : 2*e ≤ 20*T*((a.c:ℝ)-M.loss j)/3
  gain : ∀ b, 2*e ≤ k+10*T*(M.gain j b-(a.g:ℝ))/3

theorem plain (hh : D.Distinct) (g : D.Regular) {j : J} (p : D.Profile j)
    (hg : ∀ b, (p.rates.g:ℝ) ≤ M.gain j b) : M.Allow j p.rates 0 0 := by
  have h := M.loss_bound hh g j p.calibrated
  constructor
  · exact le_rfl
  · unfold T; linarith only [h]
  · intro b; unfold T; linarith only [hg b]

theorem type_one {j : J} (q : D.SinglePair j) (N : Totals)
    (h₁ : M.loss j ≤ ((Profile.single q).rates.c:ℝ) - N.τ/(4*16384*T))
    (h₂ : ∀ b, ((Profile.single q).rates.g:ℝ)+N.e/(4*16384*T) ≤ M.gain j b) :
    M.Allow j (Profile.single q).rates ((5/6)*N.τ/16384) ((5/6)*(N.τ+N.ρ-443)/16384) := by
  unfold T at h₁ h₂
  ring_nf at h₁
  have h₂b (b) := h₂ b
  constructor
  · linarith only [N.tau.1]
  · unfold T; linarith only [h₁]
  · intro b; unfold T; specialize h₂b b; ring_nf at h₂b; linarith only [h₂b,N.combine]

theorem allowances (hh : D.Distinct) (g : D.Regular) {Z : D.Family}
    (H : D.DrawGainP Z M.w M.tests) (j : J) :
    let one := number (Z j).code = 100
    let N := H.numbers j
    M.Allow j (Z j).rates (if one then (5/6)*N.τ/16384 else 0)
      (if one then (5/6)*(N.τ+N.ρ-443)/16384 else 0) := by
  dsimp only
  cases hz : Z j with
  | empty no =>
    have idx : number (Profile.empty no).code = 0 := rfl
    rw [idx,ite_eq_right (by decide),ite_eq_right (by decide)]
    apply M.plain hh g
    intro b
    exact le_trans (by norm_num [Profile.rates,Rates.ofLayout,Rates.data,Profile.code,
      number]) (M.zero_nonneg hh g no b)
  | single q =>
    by_cases hp : D.pairedChild j
    · have idx : number (Profile.single q).code = 200 := by
        simp [Profile.code,hp,number]
      rw [idx,ite_eq_right (by decide),ite_eq_right (by decide)]
      exact M.plain hh g _ fun b => H.gain j _ b hz idx.ge
    · have idx : number (Profile.single q).code = 100 := by
        simp [Profile.code,hp,number]
      rw [idx,ite_eq_left rfl,ite_eq_left rfl]
      refine M.type_one q _ ?_ ?_
      · rw [← Rates.real_T]
        exact H.loss j q hz hp
      · intro b
        rw [← Rates.real_T]
        exact H.gainOne j q b hz hp
  | double p =>
    have idx : 200 ≤ number (Profile.double p).code := by
      simp only [Profile.code,doubleCode]
      split_ifs <;> decide
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact M.plain hh g _ fun b => H.gain j _ b hz idx

end SelectiveScan
end Reservations.Selection.System
