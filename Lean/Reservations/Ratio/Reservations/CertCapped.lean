import Reservations.CertLawAverage
import Reservations.CertMass

/-!
# Pooling the tail of a law at count five

The count may be shifted by any nonnegative integer. The first five
explicit probabilities and the complement determine the law uniquely.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel
open Finset
set_option maxHeartbeats 1000000

def capped (k : ℕ) (f : ℕ → ℝ) (y : Fin 6) : ℝ :=
  (1-∑ i ∈ range (5-k), f i) * (if y = 5 then 1 else 0) +
    ∑ i ∈ range (5-k), f i * (if y = BinomialLaw.cap (k+i) then 1 else 0)

theorem cap_zero (n : ℕ) : BinomialLaw.cap n = 0 ↔ n = 0 := by
  unfold BinomialLaw.cap
  rw [Fin.ext_iff]
  change min n 5 = 0 ↔ n = 0
  omega

theorem capped_zero (k : ℕ) (f : ℕ → ℝ) :
    capped k f 0 = if k = 0 then f 0 else 0 := by
  have he (n : ℕ) : (0:Fin 6) = BinomialLaw.cap n ↔ n = 0 :=
    eq_comm.trans (cap_zero n)
  unfold capped
  simp only [he,Nat.add_eq_zero_iff,show (0:Fin 6) ≠ 5 by decide,ite_false,mul_zero,zero_add]
  by_cases h : k = 0 <;> simp [h]

theorem capped_sum (k : ℕ) (f : ℕ → ℝ) (F : Fin 6 → ℝ) :
    (∑ y, capped k f y * F y) =
      F 5 + ∑ i ∈ range (5-k), (F (BinomialLaw.cap (k+i)) - F 5)*f i := by
  have hg (u : Fin 6) (c : ℝ) :
      (∑ y, c * (if y = u then 1 else 0) * F y) = c * F u := by
    simp [mul_ite,ite_mul]
  unfold capped
  simp only [add_mul,sum_add_distrib,sum_mul,hg]
  rw [sum_comm (s:=univ) (t:=range (5-k))]
  simp_rw [hg]
  simp only [sub_mul,sum_sub_distrib,one_mul,← mul_sum]
  rw [mul_comm (F 5)]
  have eq : (∑ i ∈ range (5-k), f i * F (BinomialLaw.cap (k+i))) =
      ∑ i ∈ range (5-k), F (BinomialLaw.cap (k+i))*f i :=
    sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [eq]
  ring

theorem capped_rep {f : ℕ → ℝ} (k : ℕ) (hn : ∀ i, 0 ≤ f i)
    (hu : (∑ i ∈ range (5-k), f i) ≤ 1) : LawRep k f (capped k f) := by
  refine ⟨?_,capped_zero k f,capped_sum k f⟩
  intro y
  unfold capped
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (by split_ifs <;> norm_num))
    (sum_nonneg (fun i _ => mul_nonneg (hn i) (by split_ifs <;> norm_num)))

def nodeLaw (k n s : ℕ) := capped k (meshPoint n s)

theorem node_rep {E : Endpoint} {n s : ℕ} (pass : lawOK E n s = true) (k : ℕ) :
    LawRep k (meshPoint n s) (nodeLaw k n s) :=
  capped_rep k (mesh_initial pass).1 ((mesh_initial pass).2 _)

end Reservations.Exterior.CertKernel
