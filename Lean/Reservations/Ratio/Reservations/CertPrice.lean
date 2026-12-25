import Reservations.CertCoordinates
import Reservations.CertBinomial
import Reservations.EndpointChart

/-!
# The price at the mesh knots

The integer price parameters specify the intercept and slope for each
endpoint of the nonmixed tariff. On a regular interval their affine
interpolant gives an upper bound for the exact price throughout the box.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel
open PanelChart
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

structure Header (E : Endpoint) (v : Knot) : Prop where
  pmin : E.pmin = 200
  pmax : E.pmax = 400
  e₁ : E.e1 = 1050000
  e₂ : E.e2 = 200000
  low : E.lowT = 20
  pos : 0 < E.hD
  intercept : (E.hN:ℝ) / E.hD = 100000000 * price 0.53 v.b v.r v.w v.bonus
  slope : (E.hB:ℝ) / E.hD = 160000 * (1-v.r) * v.b

def priceAt (v : Knot) (p : ℝ) :=
  price (0.53 + 0.16 * max 0 (p-3)) v.b v.r v.w v.bonus

theorem scaled_price (v : Knot) (p : ℝ) :
    100000000 * priceAt v (p/100) = 100000000 * price 0.53 v.b v.r v.w v.bonus -
      (160000 * (1-v.r) * v.b) * max 0 (p-300) := by
  unfold priceAt price
  rcases le_total p 300 with h | h
  · rw [max_eq_left (by linarith : p/100-3 ≤ 0), max_eq_left (by linarith : p-300 ≤ 0)]
    ring
  · rw [max_eq_right (by linarith : 0 ≤ p/100-3), max_eq_right (by linarith : 0 ≤ p-300)]
    ring

theorem real_sub_floor (m n : ℕ) : ((m-n:ℕ):ℝ) = max 0 ((m:ℝ)-n) := by
  rcases le_total n m with h|h
  · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]

theorem Hf_bound {E : Endpoint} {v : Knot} (header : Header E v) (p : ℕ) :
    100000000 * priceAt v (p/100) ≤ (Hf E p : ℝ) := by
  have h := (nat_round header.pos (E.hN - E.hB*(p-300))).2
  refine le_trans ?_ h
  rw [real_sub_floor, Nat.cast_mul, real_sub_floor, Nat.cast_ofNat]
  rw [scaled_price, ← header.intercept, ← header.slope, div_mul_eq_mul_div, ← sub_div]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)

theorem lerp_price {V l h : ℕ} (reg : RegularPiece V l h)
    (v : Knot) (u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) :
    let a : ℝ := ↑(Nat.max 200 (100+(V+l)))
    let b : ℝ := ↑(Nat.max 200 (100+(V+h)))
    priceAt v (affL u a b / 100) = affL u (priceAt v (a/100)) (priceAt v (b/100)) := by
  intro a b
  have low : a ≤ affL u a b ∧ affL u a b ≤ b := by
    have hab : a ≤ b := by
      have hl := reg.1
      unfold a b
      exact_mod_cast (show max 200 (100+(V+l)) ≤ max 200 (100+(V+h)) by omega)
    unfold affL
    constructor <;> nlinarith [hu.1,hu.2]
  have branch : b ≤ 300 ∨ 300 ≤ a := by
    rcases reg.2.2.2.2 with hb|ha
    · left
      unfold b
      exact_mod_cast (show max 200 (100+(V+h)) ≤ 300 by omega)
    · right
      unfold a
      exact_mod_cast (show 300 ≤ max 200 (100+(V+l)) by omega)
  unfold priceAt price
  rcases branch with h|h
  · rw [max_eq_left (by linarith : affL u a b / 100 - 3 ≤ 0),
      max_eq_left (by linarith : a/100-3 ≤ 0), max_eq_left (by linarith : b/100-3 ≤ 0)]
    unfold affL
    ring
  · rw [max_eq_right (by linarith : 0 ≤ affL u a b / 100 - 3),
      max_eq_right (by linarith : 0 ≤ a/100-3), max_eq_right (by linarith : 0 ≤ b/100-3)]
    unfold affL
    ring


def extra (E : Endpoint) (V l : ℕ) := cond (Nat.blt (V+l) E.lowT) E.e1 0

theorem box_fees (E : Endpoint) (k V A : ℕ) (p : P5) (l h j t : ℕ) :
    let B := leafBox E k V A p l h j t
    B.reals.t0 = ((Hf E (Nat.max E.pmin (100+(V+l))):ℕ):ℝ) + extra E V l ∧
    B.reals.t1 = ((Hf E (Nat.max E.pmin (100+(V+h))):ℕ):ℝ) + extra E V l := by
  intro B
  have ht (x : ℕ) : (↑(cond (Nat.blt (V+l) E.lowT) (x+E.e1) x) : ℝ) =
      (x:ℝ) + extra E V l := by
    unfold extra
    cases Nat.blt (V+l) E.lowT <;> simp
  exact ⟨ht _, ht _⟩

theorem box_price {E : Endpoint} {v : Knot} (hdr : Header E v)
    (k V A : ℕ) (p : P5) (l h j t : ℕ) (reg : RegularPiece V l h)
    (u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) :
    let B := leafBox E k V A p l h j t
    priceAt v (affL u B.reals.p0 B.reals.p1 / 100) + extra E V l / 10^8 ≤
      affL u B.reals.t0 B.reals.t1 / 10^8 := by
  intro B
  let a := Nat.max 200 (100+(V+l))
  let b := Nat.max 200 (100+(V+h))
  obtain ⟨ht₀,ht₁⟩ := box_fees E k V A p l h j t
  have h₀ : B.reals.p0 = (a:ℝ) := by
    change ((Nat.max E.pmin (100+(V+l)):ℕ):ℝ) = _
    rw [hdr.pmin]
  have h₁ : B.reals.p1 = (b:ℝ) := by
    change ((Nat.max E.pmin (100+(V+h)):ℕ):ℝ) = _
    rw [hdr.pmin]
  rw [hdr.pmin] at ht₀ ht₁
  rw [h₀,h₁,ht₀,ht₁]
  have fact : priceAt v (affL u a b / 100) = affL u (priceAt v (a/100)) (priceAt v (b/100)) :=
    lerp_price reg v u hu
  rw [fact]
  unfold affL
  linarith only [mul_le_mul_of_nonneg_left (Hf_bound hdr a) (sub_nonneg.mpr hu.2),
    mul_le_mul_of_nonneg_left (Hf_bound hdr b) hu.1]

end Reservations.Exterior.CertKernel
