import Reservations.MixedTransform
import Reservations.CountShort
import Reservations.UltraSegments

/-!
# The finite mixed-law test

Rows use integer weights. A strengthened low-order test substitutes two rows
for the fourth coordinate. At means below two, the untested rows have support
entirely among counts three to five.
-/
namespace Reservations.Exterior.CertKernel.Mixed
open Reservations.Exterior.CertKernel.Count
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

def lift4 (s : ℕ) (r : Row) : Row :=
  ⟨(400-s)*r.a,(400-s)*r.b,(400-s)*r.c,(400-s)*r.d,400*r.e,0⟩
def lift5 (s : ℕ) (r : Row) : Row :=
  ⟨300000*r.a,300000*r.b,300000*r.c,300000*r.d,300000*r.e,s*(600+s)*r.e⟩
def cut (r : Row) : Row := ⟨r.a,r.b,r.c,r.d,r.e,0⟩

def expand (strong : Bool) (s : ℕ) (r : Row) : List Row :=
  if keep r then
    if strong then
      if r.e = 0 then [cut r] else [lift4 s r,lift5 s r]
    else [r]
  else []

def family (strong : Bool) (s : ℕ) : List Row := (rows s).flatMap (expand strong s)

def tested (E : Endpoint) (T : Ultra.Packed) (strong : Bool) (s : ℕ) :=
  (family strong s).all (Ultra.check E T s)

def Segment (E : Endpoint) (T : Ultra.Packed) (lo len : ℕ) : Prop :=
  ∀ s : ℕ, lo ≤ s → s < lo + len → ∃ strong : Bool, tested E T strong s = true

theorem single {E : Endpoint} {T : Ultra.Packed} {strong : Bool} {s : ℕ}
    (h : tested E T strong s = true) : Segment E T s 1 := by
  intro t ha hb
  have ht : t = s := by omega
  subst t
  exact ⟨strong,h⟩

theorem join {E : Endpoint} {T : Ultra.Packed} (lo a b : ℕ)
    (ha : Segment E T lo a) (hb : Segment E T (lo+a) b) :
    Segment E T lo (a+b) := by
  intro t ht ht'
  by_cases h : t < lo+a
  · exact ha t ht h
  · exact hb t (by omega) (by omega)

def AllRows (E : Endpoint) : Prop :=
  ∃ T : Ultra.Packed, Ultra.Tables E T ∧ Segment E T 0 141

noncomputable section

theorem smooth_tail {v : ℝ} {g : Fin 6 → ℝ} (h : ∀ j : Fin 6, 3 ≤ j.val → 0 ≤ g j)
    (hv : 0 ≤ v) (hv' : v < 4) (strong : Bool) : ∀ j : Fin 6, 3 ≤ j.val → 0 ≤ adjust strong v g j := by
  intro j hj
  have h₄ := h 4 (by decide)
  have h₅ := h 5 (by decide)
  have hv₄ := sub_pos.mpr hv'
  cases strong with
  | false => exact h j hj
  | true =>
    change 0 ≤ smooth v g j
    unfold smooth
    split_ifs
    all_goals first | exact h j hj | exact le_rfl | apply le_min <;> positivity

theorem lift_sound {s : ℕ} (hs : s ≤ 140) {r : Row} {g : Fin 6 → ℝ}
    (h₄ : 0 ≤ (lift4 s r).real.dot g) (h₅ : 0 ≤ (lift5 s r).real.dot g) :
    0 ≤ r.real.dot (smooth (s/100) g) := by
  have hs' : (s:ℝ) ≤ 140 := by exact_mod_cast hs
  have hd : 0 < 4-(s:ℝ)/100 := by linarith
  simp only [lift4,lift5,Row.real,Vector.dot,Nat.cast_mul,Nat.cast_sub (show s ≤ 400 by omega)] at h₄ h₅
  push_cast at h₄ h₅
  change 0 ≤ (r.a:ℝ)*g 0 + r.b*g 1 + r.c*g 2 + r.d*g 3 +
    r.e*min (4*g 4/(4-s/100)) (g 4 + (s:ℝ)/100*(6+s/100)/30*g 5) + r.f*0
  rcases le_total (4*g 4/(4-s/100)) (g 4 + (s:ℝ)/100*(6+s/100)/30*g 5) with h|h
  · rw [min_eq_left h]
    apply nonneg_of_mul_nonneg_right _ hd
    rw [mul_add,mul_add,← mul_assoc _ _ (_ / _),mul_comm _ (r.e : ℝ),mul_assoc,mul_div_cancel₀ _ hd.ne']
    linarith only [h₄]
  · rw [min_eq_right h]
    linarith only [h₅]

theorem expand_sound {s : ℕ} (hs : s ≤ 140) {g : Fin 6 → ℝ}
    (hg : ∀ j : Fin 6, 3 ≤ j.val → 0 ≤ g j)
    {strong : Bool} {r : Row} (checks : ∀ t ∈ expand strong s r, 0 ≤ t.real.dot g) :
    0 ≤ r.real.dot (adjust strong (s/100) g) := by
  by_cases h : keep r = true
  · cases strong with
    | false => exact checks r (by simp [expand,h])
    | true =>
      by_cases he : r.e = 0
      · have hc := checks (cut r) (by simp [expand,h,he])
        change 0 ≤ (r.a:ℝ)*g 0 + r.b*g 1 + r.c*g 2 + r.d*g 3 +
          r.e*smooth (s/100) g 4 + r.f*0
        simp only [cut,Row.real,Vector.dot,he,Nat.cast_zero,zero_mul,mul_zero] at hc ⊢
        exact hc
      · exact lift_sound hs (checks _ (by simp [expand,h,he])) (checks _ (by simp [expand,h,he]))
  · have hs' : (s:ℝ) ≤ 140 := by exact_mod_cast hs
    exact removed (smooth_tail hg (by positivity) (by linarith) strong) h

theorem row_tests {s : ℕ} (hs : s ≤ 140) {g : Fin 6 → ℝ}
    (hg : ∀ j : Fin 6, 3 ≤ j.val → 0 ≤ g j)
    {strong : Bool} (checks : ∀ t ∈ family strong s, 0 ≤ t.real.dot g) :
    Tests (s/100) (adjust strong (s/100) g) := by
  apply tests_of_rays
  intro w hw
  obtain ⟨r,hr,q,hq,he⟩ := row_of_ray (s:=s) hw
  have h := expand_sound hs hg (strong:=strong) (r:=r)
    (fun t ht => checks t (List.mem_flatMap.mpr ⟨r,hr,ht⟩))
  rw [he] at h
  apply nonneg_of_mul_nonneg_right _ hq
  simp only [Vector.scale,Vector.dot] at h ⊢
  linarith only [h]

end
end Reservations.Exterior.CertKernel.Mixed
