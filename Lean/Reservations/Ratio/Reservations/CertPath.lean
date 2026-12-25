import Reservations.CertSample
import Reservations.CertGeometry
import Reservations.EndpointLaws

/-!
# The path between two adjacent sampled means

For fixed d, shift and trial count, this parametrization interpolates
the sum of the other two probabilities while preserving their order.
The price breakpoints stay outside the open segment. The true mean
always remains in range of the floors selected at both ends.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel
open Finset PanelChart
set_option maxHeartbeats 1150000
set_option maxRecDepth 5200

def trialHi (a w : ℝ) := (w + a*min w (200-w))/200

def trialLo (a w : ℝ) := (w - a*min w (200-w))/200

theorem trialSum (a w : ℝ) : trialHi a w + trialLo a w = w/100 := by
  unfold trialHi trialLo
  ring

theorem ordered_trial {a w : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 200) :
    0 ≤ trialLo a w ∧ trialLo a w ≤ trialHi a w ∧ trialHi a w ≤ 1 := by
  have hp : 0 ≤ min w (200-w) := le_min hw (by linarith)
  have hx : a*min w (200-w) ≤ min w (200-w) := mul_le_of_le_one_left hp ha.2
  have h₀ := mul_nonneg ha.1 hp
  have h₁ := hx.trans (min_le_left _ _)
  have h₂ := hx.trans (min_le_right _ _)
  unfold trialLo trialHi
  constructor
  · linarith
  constructor <;> linarith

theorem alpha_trial (q : LawData) : ∃ a : ℝ, (0 ≤ a ∧ a ≤ 1) ∧
    trialHi a (100*(q.q₂+q.q₃)) = q.q₂ ∧ trialLo a (100*(q.q₂+q.q₃)) = q.q₃ := by
  obtain ⟨a,ha,h⟩ := alpha_exists q.h₃ q.h₃₂ q.q₂_bounds.2
  refine ⟨a,ha,?_,?_⟩ <;> simp only [trialHi,trialLo] <;> linarith only [h]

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
  have h₂ : R ≤ 300 := cov.bound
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

end Reservations.Exterior.CertKernel
