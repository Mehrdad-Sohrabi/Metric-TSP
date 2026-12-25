import Reservations.MeanMix
import Reservations.BinomialLaw

/-!
# The price-weighted expectation of independent trials

Condition on one trial at a time. A shifted binomial is the last
group to be averaged. This gives bounds uniform in the trial count,
including at a zero or unit success probability.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Mean
open Finset
open BinomialLaw (binExp binLaw cap)
set_option maxHeartbeats 900000

theorem bin_succ (F : ℕ → ℝ) (k m : ℕ) (p : ℝ) :
    binExp F k (m+1) p = (1-p)*binExp F k m p + p*binExp F (k+1) m p := by
  let A := fun i : ℕ => F (k+i) * ((m.choose i:ℝ) * p^i * (1-p)^(m+1-i))
  let B := fun i : ℕ => if i = 0 then (0:ℝ) else
    F (k+i) * ((m.choose (i-1):ℝ) * p^i * (1-p)^(m+1-i))
  have h (i : ℕ) : F (k+i)*(((m+1).choose i:ℝ)*p^i*(1-p)^(m+1-i)) = A i + B i := by
    cases i with
    | zero => simp [A,B]
    | succ i =>
      simp only [A,B,Nat.choose_succ_succ,Nat.cast_add,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      ring
  unfold binExp
  rw [sum_congr (f:=fun i => F (k+i)*(((m+1).choose i:ℝ)*p^i*(1-p)^(m+1-i)))
    (g:=fun i => A i + B i) rfl (fun i _ => h i),sum_add_distrib]
  congr 1
  · have hlast : A (m+1) = 0 := by simp [A]
    rw [sum_range_succ,hlast,add_zero,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    unfold A
    rw [show m+1-i = m-i+1 by omega,pow_succ (1-p)]
    ring
  · have hfirst : B 0 = 0 := by simp [B]
    rw [sum_range_succ',hfirst,add_zero,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [B,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Nat.add_sub_add_right,
      pow_succ p,show k+(i+1) = k+1+i by omega]
    ring

theorem moving_bin {p : ℝ → ℝ} {r A : ℝ} (hp : Trial p r)
    (F : ℕ → ℝ) (hF : ∀ i, 0 ≤ F i ∧ F i ≤ A) (k m : ℕ) :
    Bounds (fun t => binExp F k m (p t)) A ((m*r)*A) (2*(m*r)^2*A) := by
  induction m generalizing k with
  | zero =>
    simp [binExp]

    exact Bounds.const (hF k)
  | succ m ih =>
    have h := Bounds.mix hp (ih k) (ih (k+1))
    simp only [bin_succ,Nat.cast_succ]
    refine h.weaken (le_of_eq (by ring)) ?_
    have hA := (hF k).1.trans (hF k).2
    nlinarith only [mul_nonneg (sq_nonneg r) hA]

theorem moving_bin_small {p : ℝ → ℝ} {r : ℝ} (hp : Trial p r)
    (F : Fin 6 → ℝ) (hF : ∀ i, 0 ≤ F i ∧ F i ≤ 0.70) (k m : ℕ) (hm : m*r ≤ 0.01) :
    Bounds (fun t => ∑ j, binLaw k m (p t) j * F j) 0.70 0.007 0.00014 := by
  have h (t : ℝ) : (∑ j, binLaw k m (p t) j * F j) = binExp (fun i => F (cap i)) k m (p t) := by
    unfold binLaw binExp
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  simp_rw [h]
  have hs := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg m) hp.rate_nonneg) hm 2
  exact (moving_bin hp (fun i => F (cap i)) (fun i => hF _) k m).weaken
    (by linarith only [hm]) (by linarith only [hs])

theorem mixed_charge {d : ℝ} {q₂ q₃ p : ℝ → ℝ} {x y r : ℝ}
    (hd : 0 ≤ d ∧ d ≤ 1) (h₂ : Trial q₂ x) (h₃ : Trial q₃ y) (hp : Trial p r)
    (hxy : x+y ≤ 0.01) (k m : ℕ) (hm : (m:ℝ)*r ≤ 0.01)
    (F : MatrixLaw.Out → ℝ) (hF : ∀ i, 0 ≤ F i ∧ F i ≤ 0.70) :
    Bounds (fun t => ∑ o, MatrixLaw.pr d (q₂ t) (q₃ t) (binLaw k m (p t)) o * F o)
      0.70 0.014 0.00049 := by
  let g (i j l : Bool) (t : ℝ) := ∑ u, binLaw k m (p t) u * F (i,j,l,u)
  let h (i j : Bool) := blend q₃ (g i j false) (g i j true)
  let b (i : Bool) := blend q₂ (h i false) (h i true)
  have hg (i j l : Bool) : Bounds (g i j l) 0.70 0.007 0.00014 :=
    moving_bin_small hp (fun u => F (i,j,l,u)) (fun _ => hF _) k m hm
  have hh (i j : Bool) := Bounds.mix h₃ (hg i j false) (hg i j true)
  have hb (i : Bool) := Bounds.mix h₂ (hh i false) (hh i true)
  have hd' := Trial.const hd
  have hb' := Bounds.mix hd' (hb true) (hb false)
  have he (t : ℝ) :
      (∑ o, MatrixLaw.pr d (q₂ t) (q₃ t) (binLaw k m (p t)) o * F o) =
      blend (fun _ => d) (b true) (b false) t := by
    have H (i j l : Bool) :
        (∑ u, MatrixLaw.pr d (q₂ t) (q₃ t) (binLaw k m (p t)) (i,j,l,u) * F (i,j,l,u)) =
        (if i then 1-d else d) * (if j then q₂ t else 1-q₂ t) *
        (if l then q₃ t else 1-q₃ t) * g i j l t := by
      simp only [MatrixLaw.pr,g,mul_assoc,mul_sum]
    simp only [MatrixLaw.Out,Fintype.sum_prod_type,Fintype.sum_bool,H,ite_true,
      Bool.false_eq_true,ite_false,b,h,blend]
    ring
  simp_rw [he]
  refine hb'.weaken (by linarith only [hxy]) ?_
  have h₁ := pow_le_pow_left₀ (add_nonneg h₂.rate_nonneg h₃.rate_nonneg) hxy 2
  nlinarith only [h₁,sq_nonneg (x-y),hxy]

end Reservations.Exterior.CertKernel.Mean
