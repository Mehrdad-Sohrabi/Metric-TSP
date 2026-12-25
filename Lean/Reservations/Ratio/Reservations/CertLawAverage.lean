import Reservations.CertPhysical

/-!
# Averaging the five explicit charge levels and the tail

A truncated law represents a shifted count when each entry functional
is its constant tail plus the five explicit corrections. The first
integer bit represents failure, so it is negated in the map to outcomes.
-/

noncomputable section
namespace Reservations.Exterior.CertKernel
open Finset
open MatrixLaw (Out)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800

structure LawRep (k : ℕ) (f : ℕ → ℝ) (py : Fin 6 → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ py j
  at_zero : py 0 = if k = 0 then f 0 else 0
  avg : ∀ F : Fin 6 → ℝ, (∑ y, py y * F y) =
    F 5 + ∑ i ∈ range (5-k), (F (BinomialLaw.cap (k+i)) - F 5)*f i

def bitsMean (T : TB) (py : Fin 6 → ℝ) (a b : Fin 8) (i j r : Bool) :=
  ∑ y, py y * ((tabulated T (!i,j,r,y) a b : ℝ) / 10^8)

theorem bitsMean_eq {k : ℕ} {f : ℕ → ℝ} {py : Fin 6 → ℝ}
    (rep : LawRep k f py) (T : TB) (a b : Fin 8) (i j r : Bool) :
    bitsMean T py a b i j r = T.weighted f k a b i j r := by
  let F (y : Fin 6) := (tabulated T (!i,j,r,y) a b:ℝ) / 10^8
  have h₅ : F 5 = (T.tail:ℝ) / 10^8 := rfl
  have h (u : ℕ) (hu : u ∈ range (5-k)) :
      F (BinomialLaw.cap (k+u)) = ((T.bits i j r).shifted a b k u:ℝ)/10^8 := by
    have hu' := mem_range.mp hu
    have hlo : k+u < 5 := by omega
    simp only [F,tabulated,BinomialLaw.cap,min_eq_left hlo.le,ite_eq_left hlo,
      Bool.not_not,T5.shifted]
  change (∑ y, py y * F y) = _
  rw [rep.avg,h₅,TB.weighted,add_div,sum_div]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  rw [h u hu]
  ring

def mixThree (d q₂ q₃ : ℝ) (F : Bool → Bool → Bool → ℝ) :=
  (1-d)*((1-q₂)*(1-q₃)*F false false false + (1-q₂)*q₃*F false false true +
         q₂*(1-q₃)*F false true false + q₂*q₃*F false true true) +
  d*((1-q₂)*(1-q₃)*F true false false + (1-q₂)*q₃*F true false true +
         q₂*(1-q₃)*F true true false + q₂*q₃*F true true true)

theorem tableMean_eq {k : ℕ} {f : ℕ → ℝ} {py : Fin 6 → ℝ}
    (rep : LawRep k f py) (T : TB) (d q₂ q₃ : ℝ) (a b : Fin 8) :
    tableMean T d q₂ q₃ py a b = mixThree d q₂ q₃ (T.weighted f k a b) := by
  have h (i j r : Bool) :
      (∑ y, MatrixLaw.pr d q₂ q₃ py (i,j,r,y) *
        ((tabulated T (i,j,r,y) a b:ℝ)/10^8)) =
        (if i then 1-d else d) * (if j then q₂ else 1-q₂) *
        (if r then q₃ else 1-q₃) * T.weighted f k a b (!i) j r := by
    rw [← bitsMean_eq rep]
    simp only [MatrixLaw.pr,bitsMean,Bool.not_not,mul_sum,mul_assoc]
  unfold tableMean
  simp only [Out, Fintype.sum_prod_type, Fintype.sum_bool, h, Bool.not_true, Bool.not_false,
    ite_true,Bool.false_eq_true,ite_false,mixThree]
  ring

end Reservations.Exterior.CertKernel
