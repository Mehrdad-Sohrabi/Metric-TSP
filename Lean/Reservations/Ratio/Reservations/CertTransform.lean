import Reservations.BInterp
import Reservations.EndpointChart

/-!
# Change of coordinates in the singleton charge

The fourth column of B averages columns 1, 2 and 3 with zero-based
indices. The other seven columns are unchanged. The resulting entry
formula is valid for arbitrary vectors, independently of nonnegativity.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel
open Finset
open MatrixCorner (u)
open MatrixLaw (Out ent pr qf form)
open PanelChart
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

def mixWeight (a i : Fin 8) : ℝ :=
  if a = 3 then if i = 1 ∨ i = 2 ∨ i = 3 then 1/3 else 0
  else if i = a then 1 else 0

theorem mix_linear (z : Fin 8 → ℝ) (i : Fin 8) :
    (∑ a, z a * mixWeight a i) = u z i := by
  fin_cases i <;> norm_num [Fin.sum_univ_succ, mixWeight, u] <;> ring

def transformed (K : Fin 8 → Fin 8 → ℝ) (a b : Fin 8) :=
  ∑ i, ∑ j, mixWeight a i * K i j * mixWeight b j

def bilinear (z : Fin 8 → ℝ) (K : Fin 8 → Fin 8 → ℝ) :=
  ∑ a, ∑ b, z a * z b * K a b

theorem transform_eq (z : Fin 8 → ℝ) (K : Fin 8 → Fin 8 → ℝ) :
    bilinear z (transformed K) = ∑ i, ∑ j, u z i * K i j * u z j := by
  let F (a b i j : Fin 8) := z a * z b * (mixWeight a i * K i j * mixWeight b j)
  have swap (a : Fin 8) : (∑ b, ∑ i, ∑ j, F a b i j) = ∑ i, ∑ j, ∑ b, F a b i j := by
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have swap' (i : Fin 8) : (∑ a, ∑ j, ∑ b, F a b i j) = ∑ j, ∑ a, ∑ b, F a b i j :=
    sum_comm
  calc
    bilinear z (transformed K) = ∑ a, ∑ b, ∑ i, ∑ j, F a b i j := by
      simp only [bilinear, transformed, F, mul_sum]
    _ = ∑ i, ∑ j, ∑ a, ∑ b, F a b i j := by
      simp_rw [swap]
      rw [sum_comm]
      exact sum_congr rfl (fun i _ => swap' i)
    _ = _ := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [← mix_linear, ← mix_linear]
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => by unfold F; ring))

def charged (v : Knot) (M : ℝ) (o : Out) (i j : Fin 8) : ℝ :=
  v.b * MatrixLaw.chg (if v.ramp then 0 else v.r) 0.20 (1/30) M v.a o i j +
    (MatrixLaw.len v.r o i + MatrixLaw.len v.r o j)/2

def physical (v : Knot) (M : ℝ) (o : Out) := transformed (charged v M o)

theorem physical_eq (v : Knot) (M : ℝ) (o : Out) (z : Fin 8 → ℝ) :
    let r := if v.ramp then 0 else v.r
    bilinear z (physical v M o) =
      form v.b r 0.20 (1/30) M v.a o z +
      form 0 v.r 0.20 (1/30) M v.a o z - form 0 r 0.20 (1/30) M v.a o z := by
  intro r
  rw [physical,transform_eq]
  unfold form
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold charged ent r
  ring

def average (v : Knot) (M d q₂ q₃ : ℝ) (py : Fin 6 → ℝ) (a b : Fin 8) : ℝ :=
  ∑ o, pr d q₂ q₃ py o * physical v M o a b

theorem average_eq (v : Knot) (M d q₂ q₃ : ℝ) (py : Fin 6 → ℝ) (z : Fin 8 → ℝ) :
    bilinear z (average v M d q₂ q₃ py) =
      ∑ o, pr d q₂ q₃ py o * bilinear z (physical v M o) := by
  unfold average bilinear
  simp only [mul_sum]
  have swap (a : Fin 8) :
      (∑ b, ∑ o, z a * z b * (pr d q₂ q₃ py o * physical v M o a b)) =
      (∑ o, ∑ b, z a * z b * (pr d q₂ q₃ py o * physical v M o a b)) := sum_comm
  simp_rw [swap]
  rw [sum_comm]
  exact sum_congr rfl (fun o _ => sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => by ring)))

theorem unified_test (v : Knot) (P H M d q₂ q₃ : ℝ) (py : Fin 6 → ℝ) (z : Fin 8 → ℝ) :
    (P * (1 - d*(1-q₂)*(1-q₃)*py 0) - M*H) * (∑ i,z i)^2 -
       P*M*bilinear z (average v M d q₂ q₃ py) =
      if v.ramp then BInterp.testW P H d q₂ q₃ py v.b v.r 0.20 (1/30) M v.a z
      else BinomialLaw.test P H d q₂ q₃ py v.b v.r 0.20 (1/30) M v.a z := by
  have h : bilinear z (average v M d q₂ q₃ py) =
      qf d q₂ q₃ py v.b (if v.ramp then 0 else v.r) 0.20 (1/30) M v.a z +
      qf d q₂ q₃ py 0 v.r 0.20 (1/30) M v.a z -
      qf d q₂ q₃ py 0 (if v.ramp then 0 else v.r) 0.20 (1/30) M v.a z := by
    rw [average_eq]
    simp only [physical_eq, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib, qf]
  rw [h]
  cases v.ramp
  · simp [BinomialLaw.test]
  · simp only [BInterp.testW,MatrixLaw.qf_split,ite_true]
    ring

end Reservations.Exterior.CertKernel
