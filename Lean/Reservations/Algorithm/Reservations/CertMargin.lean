import Reservations.CertWeighted
import Reservations.CertFloor

/-!
# Uniform margin in the dense regime

At a true mean of at least 0.8, every adjacent mesh mean is at least
0.79. Thus the two branches of the checker each pay a margin of at
least 0.002. The selected floor is also valid for the true mean.
-/

noncomputable section
namespace Reservations.Exterior.CertKernel
open PanelChart Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

theorem price_increment {v : Knot} {T : TB} {n s k : ℕ} {d q₂ q₃ x : ℝ}
    (z : Fin 8 → ℝ) :
    tableForm T v n s k d q₂ q₃ 0 z = tableForm T v n s k d q₂ q₃ x z +
      meshMean k s d q₂ q₃ * x * (∑ i, z i)^2 := by
  have hp (P M A H : ℝ) (F : Bool → Bool → Bool → ℝ) :
      boxEntry P M d q₂ q₃ (H+0) A F =
        boxEntry P M d q₂ q₃ (H+x) A F + M*x := by
    unfold boxEntry
    ring
  unfold tableForm
  simp only [hp,mul_add,sum_add_distrib]
  congr 1
  simp only [← sum_mul, ← mul_sum, sq]
  ring

theorem margin_bound {E : Endpoint} {v : Knot} (hdr : Header E v)
    {k n s l h j t : ℕ} {M : ℝ} (hm : 0.79 ≤ M) :
    let B := meshBox E n s k l h j t
    (0.002 : ℝ) ≤ (B.margin : ℝ)/10^8 + M * (extra E (100*k+s) l / 10^8) := by
  change (0.002 : ℝ) ≤
    ((cond (Nat.blt (100*k+s+l) E.lowT) 0 E.e2:ℕ):ℝ)/10^8 + M * (extra E (100*k+s) l / 10^8)
  rw [extra, hdr.e₁,hdr.e₂]
  cases Nat.blt (100*k+s+l) E.lowT <;> norm_num
  linarith

theorem dense_margin {E : Endpoint} {v : Knot} {n s k : ℕ}
    (hdr : Header E v) (h₀ : E.tab0.low = 0) (pass : lawOK E n s = true)
    {M d q₂ q₃ : ℝ} (hm : 0.8 ≤ M) (hclose : |meshMean k s d q₂ q₃ - M| ≤ 0.01)
    (hd : 0 ≤ d ∧ d ≤ 1) (h₃ : 0 ≤ q₃) (h₃₂ : q₃ ≤ q₂) (h₂ : q₂ ≤ 1)
    (hmaxM : 1 + q₂ + q₃ + ((100*k+s:ℕ):ℝ)/100 ≤ 4) :
    ∃ T ∈ E.tab0 :: E.tabs, (T.low:ℝ) / 100 ≤ M ∧
      ∀ z : Fin 8 → ℝ, (∀ i, 0 ≤ z i) →
        (0.002:ℝ) * (∑ i, z i)^2 ≤ tableForm T v n s k d q₂ q₃ 0 z := by
  obtain ⟨l,h,j,t,cov,lower⟩ := weighted_sound (k:=k) hdr pass hd h₃ h₃₂ h₂ hmaxM
  have hp := abs_le.mp hclose
  have hm' : 0.79 ≤ meshMean k s d q₂ q₃ := by linarith only [hm, hp.1]
  have hc : 1-d+(q₂+q₃)+((100*k+s:ℕ):ℝ)/100 - 0.01 ≤ M := by
    unfold meshMean at hp
    linarith only [hp.2]
  obtain ⟨ht,hfl⟩ := charged_floor h₀ cov (by linarith only [hm]) hc
  refine ⟨_,ht,hfl,?_⟩
  intro z hz
  rw [price_increment (x:=extra E (100*k+s) l / 10^8)]
  have h := mul_le_mul_of_nonneg_right (margin_bound (k:=k) (n:=n) (s:=s)
    (l:=l) (h:=h) (j:=j) (t:=t) hdr hm') (sq_nonneg (∑ i,z i))
  rw [add_mul] at h
  exact h.trans (add_le_add_left (lower z hz) _)

theorem interpolation_budget :
    ((121:ℝ)*(0.01)^2 + 704*4*(1+0.70*4)*(1/2000)^2)/8 < 0.002 := by
  norm_num

end Reservations.Exterior.CertKernel
