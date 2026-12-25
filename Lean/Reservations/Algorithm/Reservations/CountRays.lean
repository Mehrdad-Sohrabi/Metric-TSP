import Reservations.CountSplit

/-!
# Explicit polynomial test laws

At means in [0,1), [1,2), [2,3) this list contains seven, nine, nine
laws respectively, including three single-count laws. At v = 3 four
of the nonsingleton names collapse to fewer cases or are absent.
The comparison uses the weights before normalization.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Count
open Finset
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

structure Vector where
  (a b c d e f : ℝ)

def Vector.val (w : Vector) (i : Fin 6) :=
  if i = 0 then w.a else if i = 1 then w.b else if i = 2 then w.c
  else if i = 3 then w.d else if i = 4 then w.e else w.f

def Vector.total (w : Vector) := w.a+w.b+w.c+w.d+w.e+w.f

def Vector.dot (w : Vector) (g : Fin 6 → ℝ) :=
  w.a*g 0+w.b*g 1+w.c*g 2+w.d*g 3+w.e*g 4+w.f*g 5

theorem Vector.dot_eq (w : Vector) (g : Fin 6 → ℝ) :
    w.dot g = ∑ i, w.val i * g i := by
  norm_num [Vector.dot,Vector.val,Fin.sum_univ_six]

theorem Vector.total_eq (w : Vector) : w.total = ∑ i, w.val i := by
  norm_num [Vector.total,Vector.val,Fin.sum_univ_six]

inductive Ray (v : ℝ) : Vector → Prop
  | a₁ (h : v < 1) : Ray v ⟨1-v,v,0,0,0,0⟩
  | a₂ (h : v < 2) : Ray v ⟨2-v,(2-v)*v,v^2,0,0,0⟩
  | a₃ (h : v < 3) : Ray v ⟨3-v,(3-v)*v,(3-v)*v^2/2,v^3/2,0,0⟩
  | a₄ : Ray v ⟨1,v,v^2/2,v^3/6,v^4/24,0⟩
  | b₂ (hl : 1 ≤ v) (h : v < 2) : Ray v ⟨0,2-v,v-1,0,0,0⟩
  | b₃ (hl : 1 ≤ v) (h : v < 3) : Ray v ⟨0,3-v,(3-v)*alpha v,beta v,0,0⟩
  | b₄ (hl : 1 ≤ v) : Ray v ⟨0,1,alpha v,beta v/3,v*beta v/12,0⟩
  | c₃ (hl : 2 ≤ v) (h : v < 3) : Ray v ⟨0,0,3-v,v-2,0,0⟩
  | c₄ (hl : 2 ≤ v) : Ray v ⟨0,0,1,(v-2)/3,v*(v-2)/12,0⟩
  | d₃ : Ray v ⟨0,0,0,1,0,0⟩
  | d₄ : Ray v ⟨0,0,0,0,1,0⟩
  | d₅ : Ray v ⟨0,0,0,0,0,1⟩

theorem tests_of_rays {v : ℝ} {g : Fin 6 → ℝ}
    (h : ∀ w, Ray v w → 0 ≤ w.dot g) : Tests v g := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro h₀
    simpa only [Vector.dot,A₁,zero_mul,add_zero] using h _ (.a₁ h₀)
  · intro h₀
    have e := h _ (.a₂ h₀)
    simp only [Vector.dot] at e
    unfold A₂
    linarith only [e]
  · intro hl h₀
    simpa only [Vector.dot,B₂,zero_mul,zero_add,add_zero] using h _ (.b₂ hl h₀)
  · rintro d (rfl|⟨hv,he⟩)
    · refine ⟨?_,?_,?_⟩
      · have h' := h _ .a₄
        simp only [Vector.dot] at h'
        unfold A
        linarith only [h']
      · intro hl
        have h' := h _ (.b₄ hl)
        simp only [Vector.dot] at h'
        unfold B
        linarith only [h']
      · intro hl
        have h' := h _ (.c₄ hl)
        simp only [Vector.dot] at h'
        unfold C
        linarith only [h']
    · have h₀ := sub_pos.mpr hv
      refine ⟨?_,?_,?_⟩
      · have h' := h _ (.a₃ hv)
        simp only [Vector.dot] at h'
        rw [← he] at h'
        apply nonneg_of_mul_nonneg_right _ h₀
        unfold A
        linarith only [h']
      · intro hl
        have h' := h _ (.b₃ hl hv)
        simp only [Vector.dot] at h'
        rw [← he] at h'
        apply nonneg_of_mul_nonneg_right _ h₀
        unfold B
        linarith only [h']
      · intro hl
        have h' := h _ (.c₃ hl hv)
        simp only [Vector.dot] at h'
        rw [← he] at h'
        apply nonneg_of_mul_nonneg_right _ h₀
        unfold C
        linarith only [h']
  · simpa [Vector.dot] using h _ .d₃
  · simpa [Vector.dot] using h _ .d₄
  · simpa [Vector.dot] using h _ .d₅

end Reservations.Exterior.CertKernel.Count
