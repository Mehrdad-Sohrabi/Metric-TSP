import Reservations.PaperProjection

/-!
# The selective comparison from the donor adjustments in §13

The proof uses the same mask, designation and adjusted panel for all
owners. Only four conditional mean tests per slot remain after the
pointwise cut tests, together with the two designation gains and the
collapse bounds in `DrawGainP`.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1700000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype Ω] [Fintype J] {M : D.SelectiveScan Ω}

structure PanelLimits {j : J} (p : D.Profile j) (f : Shift J A) (e k : ℝ) : Prop where
  neg : ∀ b, D.statistic j f b true false ≤ (holdback (number p.code):ℝ)
  sum : D.totalShift j f true + D.totalShift j f false ≤ 4*((p.rates.charge:ℝ)+e)
  low : ∀ b, (p.rates.charge:ℝ)+(p.rates.extra:ℝ)+k ≤ D.creditShift j f b
  high : ∀ b, D.creditShift j f b ≤
    (p.rates.charge:ℝ)+(p.rates.extra:ℝ)+(p.rates.debit:ℝ)

namespace PanelLimits
variable {Z : D.Family} {f : J → Shift J A} {j : J} {e k : ℝ}
    (h : PanelLimits (Z j) (f j) e k) (w : J → Bool → ℝ)

include h in
theorem preliminary (g : D.Regular) (hh : D.Distinct) (b : Bool) :
    (Z j).rates.preliminary k ((Z j).zero ^^ b) (w j b)
      (23/40-D.singleMean (revise Z w f) j b/5) := by
  have hc : D.adjustment Z w (revise Z w f) j b = D.creditShift j (f j) b := by
    have h₁ := D.stage_credit j b (increments Z w (revise Z w f))
      (fun x s hn => by simp [increments,revise,hn])
    rw [revised_statistic,revised_statistic] at h₁
    unfold creditShift
    rw [← h₁]
    simp only [adjustment,singleMean,increments,mul_sub,D.mean_sub]
    ring
  let p := Z j
  let i := p.zero ^^ b
  change p.rates.preliminary k i _ _
  have he : D.singleMean (reference Z w) j b =
      Aprice (averages p.code) i (decide (0 ≤ w j b))/4-(p.rates.diff i:ℝ)/8 :=
    D.ref_error Z w g hh j b
  by_cases hw : 0 ≤ w j b
  · have hx := (h.low b).trans_eq hc.symm
    unfold adjustment at hx
    have ha : Aprice (averages p.code) i (decide (0 ≤ w j b)) =
        (p.rates.retained i:ℝ) := by simp only [Aprice,hw,decide_true,ite_true]; rfl
    rw [ha] at he
    rw [Rates.preliminary,ite_eq_left hw]
    simp only [Rates.high,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat]
    unfold p at *
    linarith only [he,hx]
  · have hx := hc.le.trans (h.high b)
    unfold adjustment at hx
    have ha : Aprice (averages p.code) i (decide (0 ≤ w j b)) = 3/2 := by simp [Aprice,hw]
    rw [ha] at he
    rw [Rates.preliminary,ite_eq_right hw]
    simp only [Rates.low,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat]
    unfold p at *
    linarith only [he,hx]

include h in
theorem seed (g : D.Regular) (hh : D.Distinct) (u : I → ℝ)
    (allow : M.Allow j (Z j).rates e k) :
    M.Seed (D.invoice u (revise Z w f)) j (Z j) e k (w j true) (w j false) := by
  refine ⟨allow,?_,?_,?_⟩
  · intro b
    rw [D.invoice_room _ hh]
    apply room_from_increment Z w j b g hh
    exact (revised_statistic Z w f j b true false).trans_le (h.neg b)
  · let R := revise Z w f
    have he : D.jointMean (increments Z w R) j =
        D.jointMean R j-D.jointMean (reference Z w) j := by
      simp only [jointMean,increments,mul_add,mul_sub,D.mean_add,D.mean_sub]
      ring
    have hx : D.jointMean R j-D.jointMean (reference Z w) j ≤ ((Z j).rates.charge:ℝ)+e := by
      rw [← he,D.stage_joint]
      simp only [R,csum,revised_statistic]
      have hs := h.sum
      unfold totalShift at hs
      linarith only [hs]
    rw [D.ref_own Z w g hh] at hx
    rw [D.invoice_joint _ hh]
    simp only [Rates.mark,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat]
    unfold R at hx
    linarith only [hx]
  · intro b
    rw [D.invoice_error _ hh]
    refine ⟨(Z j).zero ^^ b,?_⟩
    cases b <;> exact h.preliminary w g hh _

end PanelLimits

structure SelectiveScan.Allocation (M : D.SelectiveScan Ω) where
  Z : D.Family
  shifts : J → Shift J A
  gains : D.DrawGainP Z M.w M.tests
  means : ∀ j, let one := number (Z j).code = 100
               let N := gains.numbers j
               PanelLimits (Z j) (shifts j)
                 (if one then (5/6)*N.τ/16384 else 0)
                 (if one then (5/6)*(N.τ+N.ρ-443)/16384 else 0)
  cuts : ∀ w : J → Bool → ℝ, let f := revise Z w shifts
    D.Size f ∧ D.FourMixed f ∧ D.FourSlots f ∧ D.FiveSlots f

theorem SelectiveScan.Allocation.donors (a : M.Allocation) (hh : D.Distinct)
    (g : D.Regular) : M.DonorMeans := by
  intro u r t hu hs
  obtain ⟨hf,hm,h₄,h₅⟩ := a.cuts (coefficients r t)
  refine ⟨_,D.invoice_donors hh hu hs hf hm h₄ h₅,fun j => ?_⟩
  exact ⟨a.Z j,_,_,(a.means j).seed (coefficients r t) g hh u (M.allowances hh g a.gains j)⟩

end Reservations.Selection.System

namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ} {I K E Ω : Type} {G : Groups n I K} (A : Physical G E)
    {f : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx) [Fintype Ω]

theorem signed_of_selective_allocation (span : Spans G Set.univ) (cut : A.Elementary f)
    (del : A.basis.Deletable) (M : o.system.SelectiveScan Ω) (a : M.Allocation) :
    A.SignedOK f :=
  A.selective_signed o span cut del M
    (a.donors (A.system_distinct o del cut) (A.regular o span cut))

end Reservations.Cover.CycleTree.Physical
