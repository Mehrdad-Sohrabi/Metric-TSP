import Reservations.MixedCoupling
import Reservations.MixedTarget

/-! The coupled trial path in the mixed pressure range. -/
noncomputable section
namespace Reservations.Exterior.CertKernel.Mixed
open Finset PanelChart 
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500

def atMean (v : Knot) (q : LawData) (z : Fin 8 → ℝ) (s p₂ p₃ : ℝ) :=
  let r := ((100:ℝ)*q.k+s)/100
  let m := 1-q.d+p₂+p₃+r
  let P := max 2 (1+p₂+p₃+r)
  physicalTest v q.M P m q.d p₂ p₃ (BinomialLaw.binLaw q.k q.m (trialRate q.m q.y s)) z

def meanPath (v : Knot) (q : LawData) (z : Fin 8 → ℝ)
    (s : ℕ) (a x y t : ℝ) :=
  atMean v q z (s+t) (trialHi a (affL t x y)) (trialLo a (affL t x y))

theorem atMean_node (v : Knot) (q : LawData) (z : Fin 8 → ℝ) (s : ℕ) (p₂ p₃ : ℝ) :
    atMean v q z s p₂ p₃ = sampleTest v q.k s q.M q.d p₂ p₃ z
      (BinomialLaw.binLaw q.k q.m (trialRate q.m q.y s)) := by
  unfold atMean sampleTest meshExit meshMean
  push_cast
  rfl

theorem atMean_true (v : Knot) (q : LawData) (z : Fin 8 → ℝ) :
    atMean v q z (100*q.m*q.y) q.q₂ q.q₃ =
      physicalTest v q.M q.reduced q.M q.d q.q₂ q.q₃ (BinomialLaw.binLaw q.k q.m q.y) z := by
  have hr : trialRate q.m q.y (100*q.m*q.y) = q.y := by
    unfold trialRate
    split
    · rfl
    · next h =>
        have hm : (q.m:ℝ) ≠ 0 := by exact_mod_cast h
        field_simp
  have hm : 1-q.d+q.q₂+q.q₃+((100:ℝ)*q.k+100*q.m*q.y)/100 = q.M := by
    linarith only [q.heq]
  have hp : 1+q.q₂+q.q₃+((100:ℝ)*q.k+100*q.m*q.y)/100 = 1+q.M-(1-q.d) := by
    linarith only [q.heq]
  simp only [atMean,hr,hm,hp,LawData.reduced,Compose.p0]

theorem coupled_samples {q : LawData} {s : ℕ} {a x y u : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hu : 0 < u) (hu' : u < 1)
    (hs : 100*q.m*q.y = (s:ℝ)+u)
    (cov : Coupled (100*q.k+s) u (100*(q.q₂+q.q₃)) x y) :
    Sample q.k s q.M q.d (trialHi a x) (trialLo a x) ∧
    Sample q.k (s+1) q.M q.d (trialHi a y) (trialLo a y) := by
  have hcell := cov.pcell
  have he : q.M = 1-q.d + (((100*q.k+s:ℕ):ℝ) + u + 100*(q.q₂+q.q₃))/100 := by
    push_cast
    linarith only [q.heq,hs]
  let L := ((100*q.k+s:ℕ):ℝ)+x
  let R := ((100*q.k+s:ℕ):ℝ)+1+y
  have hw : 100*(q.M-(1-q.d)) = affL u L R := by
    have h := cov.mix
    unfold L R affL
    unfold affL at h
    linarith only [he,h]
  have hl : L ≤ R := hcell.order
  have h₁ : R-L ≤ 1 := hcell.width
  have h₂ : R ≤ 140 := cov.bound
  have hm₀ : L ≤ 100*(q.M-(1-q.d)) := by rw [hw,affL]; nlinarith
  have hm₁ : 100*(q.M-(1-q.d)) ≤ R := by rw [hw,affL]; nlinarith
  have h₃ : meshMean q.k s q.d (trialHi a x) (trialLo a x) = 1-q.d+L/100 := by
    unfold meshMean L
    linarith only [trialSum a x]
  have h₄ : meshMean q.k (s+1) q.d (trialHi a y) (trialLo a y) = 1-q.d+R/100 := by
    unfold meshMean R
    push_cast
    linarith only [trialSum a y]
  obtain ⟨hx₃,hx₂₃,hx₂⟩ := ordered_trial ha (cov.low.trans cov.wcell.order) cov.high
  obtain ⟨hy₃,hy₂₃,hy₂⟩ := ordered_trial ha cov.low (cov.wcell.order.trans cov.high)
  constructor
  · refine ⟨q.dense.le,?_,q.hd,hx₃,hx₂₃,hx₂,?_⟩
    · rw [h₃,abs_le]
      constructor <;> linarith only [hm₀,hm₁,h₁]
    · have := hl.trans h₂
      unfold L at this
      linarith only [this,trialSum a x]
  · refine ⟨q.dense.le,?_,q.hd,hy₃,hy₂₃,hy₂,?_⟩
    · rw [h₄,abs_le]
      constructor <;> linarith only [hm₀,hm₁,h₁]
    · unfold R at h₂
      push_cast at h₂ ⊢
      linarith only [h₂,trialSum a y]


end Reservations.Exterior.CertKernel.Mixed
