import Reservations.Envelopes
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Certifying the price between consecutive endpoints and on the unbounded ray
-/
noncomputable section
namespace Reservations.Envelope
open Form Column
set_option maxHeartbeats 1000000

def value : Form → ℝ → ℝ
  | line a b, e => (a:ℝ)*e+b
  | plus f g, e => value f e + value g e
  | top f g, e => max (value f e) (value g e)

theorem rational (f : Form) (x : Rat) : value f x = (eval f x:ℝ) := by
  induction f with
  | line a b => simp [value,eval]
  | plus f g i j => simp [value,eval,i,j]
  | top f g i j => simp [value,eval,i,j]

theorem chord (f : Form) (l r a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1) :
    value f (a*l+b*r) ≤ a*value f l+b*value f r := by
  induction f with
  | line m c =>
    simp only [value]
    nlinarith [congrArg (fun z => z*(c:ℝ)) h]
  | plus f g i j =>
    simp only [value]
    linarith
  | top f g i j =>
    simp only [value]
    exact max_le (i.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
      (j.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)))

theorem slope_bound (f : Form) {x y : ℝ} (h : x ≤ y) :
    value f y ≤ value f x + (slope f:ℝ)*(y-x) := by
  have hy := sub_nonneg.mpr h
  induction f with
  | line m c => simp only [value,slope]; linarith
  | plus f g i j => simp only [value,slope,Rat.cast_add]; linarith
  | top f g i j =>
    simp only [value,slope,Rat.cast_max]
    exact max_le (i.trans (add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hy)))
      (j.trans (add_le_add (le_max_right _ _)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hy)))

theorem panel_bound {z : Panel} (hz : z ∈ panels) {x : ℝ} (l : (z.l:ℝ) ≤ x)
    (r : x ≤ (z.r:ℝ)) : value z.form x ≤ (peak:ℝ)*x := by
  have c := List.all_eq_true.mp all_panels.2.2 z hz
  unfold good at c
  obtain ⟨nn,lt,cp,el,er⟩ := of_decide_eq_true c
  have h : (z.l:ℝ) < z.r := by exact_mod_cast lt
  have hcap : (z.cap:ℝ) ≤ peak := by exact_mod_cast cp.le
  have hnn : 0 ≤ (z.l:ℝ) := by exact_mod_cast nn
  have lh : value z.form z.l ≤ (z.cap:ℝ)*(z.l:ℝ) := by
    rw [rational]; exact_mod_cast el
  have rh : value z.form z.r ≤ (z.cap:ℝ)*(z.r:ℝ) := by
    rw [rational]; exact_mod_cast er
  let a := ((z.r:ℝ)-x)/((z.r:ℝ)-z.l)
  let b := (x-(z.l:ℝ))/((z.r:ℝ)-z.l)
  have hpos := sub_pos.mpr h
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr r) hpos.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr l) hpos.le
  have hab : a+b = 1 := by unfold a b; field_simp; ring
  have eq : a*z.l+b*z.r = x := by unfold a b; field_simp; ring
  have ch := chord z.form z.l z.r a b ha hb hab
  rw [eq] at ch
  refine ch.trans ((add_le_add (mul_le_mul_of_nonneg_left lh ha)
    (mul_le_mul_of_nonneg_left rh hb)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcap (hnn.trans l))
  exact le_of_eq (by linarith [congrArg (fun z' => (z.cap:ℝ)*z') eq])

theorem ray_bound {x : ℝ} (h : 4 ≤ x) : value (far true) x ≤ (peak:ℝ)*x := by
  let c : Rat := 6.556297646
  have h0 : value (far true) ((4:Rat):ℝ) ≤ (c:ℝ)*((4:Rat):ℝ) := by
    rw [rational]; exact_mod_cast ray.1
  have h1 : (slope (far true):ℝ) ≤ (c:ℝ) := by exact_mod_cast ray.2.1
  have h2 : (c:ℝ) ≤ peak := by exact_mod_cast ray.2.2
  push_cast at h0
  refine le_trans (slope_bound (far true) h) ?_
  have b := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h)
  have p := mul_le_mul_of_nonneg_right h2 (show 0 ≤ x by linarith)
  linarith

/-- A local remaining child may use either valid formula at a boundary. -/
def Majorized (e charge : ℝ) : Prop :=
  (∃ z ∈ panels, (z.l:ℝ) ≤ e ∧ e ≤ (z.r:ℝ) ∧ charge ≤ value z.form e) ∨
  (4 ≤ e ∧ charge ≤ value (far true) e)

theorem Majorized.le {e charge : ℝ} (h : Majorized e charge) :
    charge ≤ (peak:ℝ)*e := by
  rcases h with ⟨z,hz,hl,hr,b⟩ | ⟨hx,b⟩
  · exact b.trans (panel_bound hz hl hr)
  · exact b.trans (ray_bound hx)

end Reservations.Envelope
