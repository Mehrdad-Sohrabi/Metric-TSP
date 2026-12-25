import Reservations.CertCoverage
import Reservations.CertControlBox
import Mathlib.Tactic.FieldSimp

/-!
# Coordinates of each accepted box

Parameter V is the mean of the rest law in hundredths. The variables
w and d of `Contains` are also in hundredths. The inputs q₂, q₃, d to
`coordinates` use the original units of the manuscript. The algebra works
at degenerate boxes, including w = 0 and w = 2.
-/

namespace Reservations.Exterior.CertKernel
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

/-- Actual box input used at a leaf of the splitting algorithm. -/
def leafBox (E : Endpoint) (k V A : ℕ) (p : P5) (l h j t : ℕ) :=
  IntBox.ofInputs V A l h j t (Nat.blt (V+l) E.lowT)
    (Hf E (Nat.max E.pmin (100+(V+l)))) (Hf E (Nat.max E.pmin (100+(V+h))))
    E.e1 E.e2 E.pmin (emK k (chargedTable E V l t) p)

theorem fraction {x l h : ℝ} (hl : l ≤ x) (hh : x ≤ h) :
    ∃ u : ℝ, (0 ≤ u ∧ u ≤ 1) ∧ affL u l h = x := by
  rcases (hl.trans hh).eq_or_lt with hd|hd
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [affL]; linarith⟩
  have pos := sub_pos.mpr hd
  refine ⟨(x-l)/(h-l),⟨div_nonneg (sub_nonneg.mpr hl) pos.le,
    (div_le_one pos).mpr (by linarith)⟩,?_⟩
  unfold affL
  field_simp
  ring

theorem alpha_exists {q₂ q₃ : ℝ} (h₃ : 0 ≤ q₃) (h₃₂ : q₃ ≤ q₂) (h₂ : q₂ ≤ 1) :
    ∃ α : ℝ, (0 ≤ α ∧ α ≤ 1) ∧
      α * min (100*(q₂+q₃)) (200-100*(q₂+q₃)) = 100*(q₂-q₃) := by
  obtain ⟨α,ha,hα⟩ := fraction (show 0 ≤ 100*(q₂-q₃) by linarith)
    (show 100*(q₂-q₃) ≤ min (100*(q₂+q₃)) (200-100*(q₂+q₃)) from
      le_min (by linarith) (by linarith))
  exact ⟨α,ha,by simpa [affL] using hα⟩

def spanN (x : ℕ) : ℕ := min x (200-x)

theorem span_lt (x : ℕ) : spanN x ≤ x := min_le_left _ _

theorem span_affine {V l h : ℕ} (reg : RegularPiece V l h)
    {u w : ℝ} (hwu : affL u l h = w) (hw : (l:ℝ) ≤ w) (hw' : w ≤ (h:ℝ)) :
    affL u (spanN l) (spanN h) = min w (200-w) := by
  unfold RegularPiece at reg
  rcases reg.2.2.1 with top|bot
  · have sl : spanN l = l := min_eq_left (by omega)
    have sh : spanN h = h := min_eq_left (by omega)
    have hi : (h:ℝ) ≤ 100 := by exact_mod_cast top
    rw [sl, sh, hwu, min_eq_left (by linarith)]
  · have sl : spanN l = 200-l := min_eq_right (by omega)
    have sh : spanN h = 200-h := min_eq_right (by omega)
    have lo : 100 ≤ (l:ℝ) := by exact_mod_cast bot
    rw [sl, sh, Nat.cast_sub (by omega : l ≤ 200), Nat.cast_sub (by omega : h ≤ 200),
      min_eq_right (by linarith : 200-w ≤ w)]
    push_cast
    rw [← hwu]
    unfold affL
    ring

theorem scaled_p {V l h : ℕ} (reg : RegularPiece V l h)
    {u w : ℝ} (hwu : affL u l h = w) (hw : (l:ℝ) ≤ w) (hw' : w ≤ (h:ℝ)) :
    affL u (Nat.max 200 (100+(V+l))) (Nat.max 200 (100+(V+h))) =
      max 200 (100 + (V:ℝ) + w) := by
  unfold RegularPiece at reg
  change affL u ((max 200 (100+(V+l)) : ℕ):ℝ) ((max 200 (100+(V+h)) : ℕ):ℝ) = _
  rcases reg.2.2.2.1 with top|bot
  · have hi : (V:ℝ) + h ≤ 100 := by exact_mod_cast top
    rw [max_eq_left (by omega : 100+(V+l) ≤ 200),max_eq_left (by omega : 100+(V+h) ≤ 200),
      max_eq_left (by linarith : 100+(V:ℝ)+w ≤ 200)]
    push_cast
    unfold affL
    ring
  · have lo : 100 ≤ (V:ℝ) + l := by exact_mod_cast bot
    rw [max_eq_right (by omega : 200 ≤ 100+(V+l)),max_eq_right (by omega : 200 ≤ 100+(V+h)),
      max_eq_right (by linarith : 200 ≤ 100+(V:ℝ)+w)]
    push_cast
    rw [← hwu]
    unfold affL
    ring

theorem scaled_yz {V l h : ℕ} (reg : RegularPiece V l h)
    {u w : ℝ} (hwu : affL u l h = w) (hw : (l:ℝ) ≤ w) (hw' : w ≤ (h:ℝ)) (α : ℝ) :
    affL α (affL u l h) (affL u (↑(l + spanN l : ℕ)) (↑(h + spanN h : ℕ))) =
         w + α * min w (200-w) ∧
    affL α (affL u l h) (affL u (↑(l - spanN l : ℕ)) (↑(h - spanN h : ℕ))) =
         w - α * min w (200-w) := by
  have hspan := span_affine reg hwu hw hw'
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub (span_lt l),Nat.cast_sub (span_lt h),
    ← hspan, ← hwu]
  unfold affL
  constructor <;> ring

theorem coordinates {E : Endpoint} {k V A l h j t : ℕ} {p : P5}
    (hmin : E.pmin = 200) {d q₂ q₃ : ℝ}
    (h₃ : 0 ≤ q₃) (h₃₂ : q₃ ≤ q₂) (h₂ : q₂ ≤ 1)
    (cov : Contains V (100*(q₂+q₃)) (100*d) l h j t) :
    let B := (leafBox E k V A p l h j t).reals
    ∃ δ u α : ℝ, (0 ≤ δ ∧ δ ≤ 1) ∧ (0 ≤ u ∧ u ≤ 1) ∧ (0 ≤ α ∧ α ≤ 1) ∧
      affL u l h = 100*(q₂+q₃) ∧
      affL δ B.dl B.dh / 100 = d ∧
      (affL u B.m0 B.m1 - affL δ B.dl B.dh) / 100 = 1-d+q₂+q₃+(V:ℝ)/100 ∧
      affL u B.p0 B.p1 / 100 = max 2 (1+q₂+q₃+(V:ℝ)/100) ∧
      YL B α u / 200 = q₂ ∧ ZL B α u / 200 = q₃ := by
  intro B
  obtain ⟨δ,hδ,hd⟩ := fraction cov.dlo cov.dhi
  obtain ⟨u,hu,hw⟩ := fraction cov.wlo cov.whi
  obtain ⟨α,hα,ha⟩ := alpha_exists h₃ h₃₂ h₂
  have hp := scaled_p cov.piece hw cov.wlo cov.whi
  obtain ⟨hy,hz⟩ := scaled_yz cov.piece hw cov.wlo cov.whi α
  have he : affL δ B.dl B.dh = 100*d := hd
  refine ⟨δ,u,α,hδ,hu,hα,hw,?_,?_,?_,?_,?_⟩
  · rw [he]; ring
  · rw [he]
    change (affL u ((100+(V+l) : ℕ):ℝ) ((100+(V+h) : ℕ):ℝ) - 100*d) / 100 = _
    push_cast
    unfold affL at hw ⊢
    linarith only [hw]
  · change affL u (Nat.max E.pmin (100+(V+l))) (Nat.max E.pmin (100+(V+h))) / 100 = _
    rw [hmin, hp, ← max_div_div_right (by norm_num : (0:ℝ) ≤ 100)]
    congr 1 <;> ring
  · change affL α (affL u l h) (affL u (↑(l + spanN l : ℕ)) (↑(h + spanN h : ℕ))) / 200 = _
    rw [hy, ha]; ring
  · change affL α (affL u l h) (affL u (↑(l - spanN l : ℕ)) (↑(h - spanN h : ℕ))) / 200 = _
    rw [hz, ha]; ring

end Reservations.Exterior.CertKernel
