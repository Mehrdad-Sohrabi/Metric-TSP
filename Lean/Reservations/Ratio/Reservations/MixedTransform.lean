import Reservations.MixedMoment
/-! ## Applying the sharp tail inequality before the remaining scalar tests -/
noncomputable section
namespace Reservations.Exterior.CertKernel.Mixed
open Finset BinomialLaw Reservations.Exterior.CertKernel.Count
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

def redistribute (v : ℝ) (p : Fin 6 → ℝ) (j : Fin 6) :=
  if j = 4 then fourth v p/4 else if j = 5 then p 5 + p 4 - fourth v p/4 else p j

theorem redistribution {v : ℝ} {p : Fin 6 → ℝ} (hp : Shape v p) :
    Shape v (redistribute v p) := by
  have hh : fourth v p ≤ 4*p 4 := hp.le₄
  have h₀ : 0 ≤ fourth v p := hp.nn₃
  refine ⟨?_,?_,hp.le₁,hp.nn₁,hp.le₂,hp.nn₂,hp.le₃,hp.nn₃,?_⟩
  · intro j
    unfold redistribute
    split_ifs
    · positivity
    · linarith only [hp.nn 5,hh]
    · exact hp.nn j
  · have h := hp.sum
    rw [Fin.sum_univ_six] at h ⊢
    change p 0 + p 1 + p 2 + p 3 + fourth v p/4 + (p 5+p 4-fourth v p/4) = 1
    linarith only [h]
  · change fourth v p ≤ 4*(fourth v p/4)
    linarith

def adjust (strong : Bool) (v : ℝ) (g : Fin 6 → ℝ) : Fin 6 → ℝ :=
  if strong then smooth v g else g

theorem certify {k m : ℕ} {y v : ℝ} (hy : 0 ≤ y ∧ y ≤ 1) (hv : (k:ℝ)+m*y=v)
    (hv' : v < 4) (strong : Bool) {g : Fin 6 → ℝ} (hg : 0 ≤ g 5)
    (ht : Tests v (adjust strong v g)) :
    0 ≤ ∑ i, binLaw k m y i*g i := by
  have hp := shape k m hy
  rw [hv] at hp
  cases strong with
  | false => exact hp.certify ht
  | true =>
    have h₀ : 0 ≤ v := by rw [← hv];have := hy.1;positivity
    have h := (redistribution hp).certify ht
    have h' := fourth_le hp h₀ hv' hg (strong_bound k m hy hv)
    let p := binLaw k m y
    rw [Fin.sum_univ_six] at h ⊢
    change 0 ≤ p 0*g 0 + p 1*g 1 + p 2*g 2 + p 3*g 3 +
      fourth v p/4 * smooth v g 4 + (p 5+p 4-fourth v p/4)*0 at h
    unfold p at h
    linarith only [h,h']

end Reservations.Exterior.CertKernel.Mixed
