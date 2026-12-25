import Reservations.MixedHeaders
import Reservations.CountPanels
/-! # Mixed mesh price and margin comparisons -/
noncomputable section
namespace Reservations.Exterior.CertKernel.Mixed
open PanelChart Finset
open Generic (meshBox shiftedZero)
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

theorem Hf_bound {E : Endpoint} {v : Knot} (header : Header E v) (p : ℕ) :
    100000000 * priceAt v (p/100) ≤ (Hf E p : ℝ) := by
  have h := (nat_round header.pos (E.hN - E.hB*(p-300))).2
  refine le_trans ?_ h
  rw [header.slope,zero_mul,Nat.sub_zero,header.intercept]
  exact le_rfl

theorem box_price {E : Endpoint} {v : Knot} (hdr : Header E v)
    (k V A : ℕ) (p : P5) (l h j t : ℕ) (_reg : RegularPiece V l h)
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
    by unfold priceAt affL; ring
  rw [fact]
  unfold affL
  linarith only [mul_le_mul_of_nonneg_left (Hf_bound hdr a) (sub_nonneg.mpr hu.2),
    mul_le_mul_of_nonneg_left (Hf_bound hdr b) hu.1]

theorem mesh_price {E : Endpoint} {v : Knot} (hdr : Header E v)
    {k s l h j t : ℕ} {n : Generic.Bands} {q₂ q₃ d u : ℝ}
    (cov : Contains (100*k+s) (100*(q₂+q₃)) (100*d) l h j t)
    (hu : 0 ≤ u ∧ u ≤ 1) (hw : affL u l h = 100*(q₂+q₃)) :
    priceAt v (meshExit k s q₂ q₃) + extra E (100*k+s) l / 10^8 ≤
      meshPay (Generic.meshBox E n s k l h j t) u := by
  let B := Generic.meshBox E n s k l h j t
  have hp : affL u B.reals.p0 B.reals.p1 / 100 = meshExit k s q₂ q₃ := by
    let V := 100*k+s
    change affL u (Nat.max E.pmin (100+(V+l))) (Nat.max E.pmin (100+(V+h))) / 100 = _
    unfold meshExit
    rw [hdr.pmin, scaled_p cov.piece hw cov.wlo cov.whi,
      ← max_div_div_right (by norm_num : (0:ℝ) ≤ 100)]
    congr 1 <;> ring
  rw [← hp]
  exact box_price hdr k (100*k+s) (Generic.shiftedZero k n s) (n.p) l h j t cov.piece u hu

def tableForm (T : TB) (v : Knot) (n : Generic.Bands) (s k : ℕ) (d q₂ q₃ x : ℝ) (z : Fin 8 → ℝ) :=
  let P := meshExit k s q₂ q₃
  let M := meshMean k s d q₂ q₃
  let A := if k = 0 then n.f 0 else 0
  ∑ a, ∑ b, z a * z b * boxEntry P M d q₂ q₃ (priceAt v P + x) A
    (T.weighted (n.f) k a b)

theorem price_increment {v : Knot} {T : TB} {n : Generic.Bands} {s k : ℕ} {d q₂ q₃ x : ℝ}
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
    {k s l h j t : ℕ} {n : Generic.Bands} {M : ℝ} (hm : 0.79 ≤ M) :
    let B := Generic.meshBox E n s k l h j t
    (0.001 : ℝ) ≤ (B.margin : ℝ)/10^8 + M * (extra E (100*k+s) l / 10^8) := by
  change (0.001 : ℝ) ≤
    ((cond (Nat.blt (100*k+s+l) E.lowT) 0 E.e2:ℕ):ℝ)/10^8 + M * (extra E (100*k+s) l / 10^8)
  rw [extra, hdr.e₁,hdr.e₂]
  cases Nat.blt (100*k+s+l) E.lowT <;> norm_num
  linarith

theorem tableForm_eq (T : TB) (v : Knot) (k : ℕ) (n : Generic.Bands) (s : ℕ)
    (d q₂ q₃ : ℝ) (z : Fin 8 → ℝ) {py : Fin 6 → ℝ}
    (rep : LawRep k (n.f) py) :
    let P := meshExit k s q₂ q₃
    let m := meshMean k s d q₂ q₃
    tableForm T v n s k d q₂ q₃ 0 z =
      (P * (1-d*(1-q₂)*(1-q₃)*py 0) - m*priceAt v P) * (∑ i,z i)^2 -
        P*m*bilinear z (tableMean T d q₂ q₃ py) := by
  intro P m
  let C := P * (1-d*(1-q₂)*(1-q₃)*py 0) - m*priceAt v P
  have he (a b : Fin 8) :
      z a * z b * boxEntry P m d q₂ q₃ (priceAt v P + 0)
        (if k = 0 then n.f 0 else 0) (T.weighted (n.f) k a b) =
        z a * z b * C - P*m*(z a * z b * tableMean T d q₂ q₃ py a b) := by
    have heq : boxEntry P m d q₂ q₃ (priceAt v P + 0)
        (if k = 0 then n.f 0 else 0) (T.weighted (n.f) k a b) =
        C - P*m*tableMean T d q₂ q₃ py a b := by
      rw [tableMean_eq rep, ← rep.at_zero,add_zero]
      rfl
    rw [heq]
    ring
  change (∑ a, ∑ b, z a * z b * boxEntry P m d q₂ q₃ (priceAt v P + 0)
    (if k = 0 then n.f 0 else 0) (T.weighted (n.f) k a b)) = _
  simp only [he,sum_sub_distrib]
  unfold bilinear
  congr 1
  · change (∑ a, ∑ b, z a * z b * C) = C * (∑ i,z i)^2
    simp only [← sum_mul, ← mul_sum, sq]
    ring
  · simp only [mul_sum]

#print axioms mesh_price
#print axioms tableForm_eq
end Reservations.Exterior.CertKernel.Mixed
