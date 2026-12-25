import Reservations.MixedFloorScale

/-! Soundness of the integer test for every outcome and every matrix entry. -/
namespace Reservations.Exterior.CertKernel.Mixed.ScaleCheck
open Finset PanelChart Reservations.Exterior.CertKernel.Floor MatrixLaw
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

theorem raw_sound {v : Knot} {low : Nat} {u : Units} (h : Valid v low u)
    (o : Out) (i j : Fin 8) :
    (raw u o i j : ℝ) / u.den = charged v (low/100) o i j := by
  by_cases hc : 5 ≤ cnt o
  · simp only [raw, charged, chg, len, ite_eq_left hc, h.tail]
    ring
  have h4 : cnt o ≤ 4 := by omega
  have hs (k : Fin 8) : succ o k ≤ cnt o := by
    rw [← sum_succ o h4]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ k)
  have length (k : Fin 8) :
      (u.half (1 + cnt o - succ o k) : ℝ) / u.den = len v.r o k / 2 := by
    rw [len, ite_eq_right hc]
    have := hs k
    apply h.half <;> omega
  change (↑(if 5 ≤ cnt o then u.tail else
    (if i ≠ j ∨ i = 7 then u.pair (2+cnt o-succ o i-succ o j) else 0) +
    (u.half (1+cnt o-succ o i) + u.half (1+cnt o-succ o j))) : ℝ) / u.den = _
  rw [ite_eq_right hc, Nat.cast_add, Nat.cast_add, add_div, add_div, length, length, charged,
    chg, ite_eq_right hc, add_div]
  by_cases hij : i ≠ j ∨ i = 7
  · rw [ite_eq_left hij, ite_eq_left hij]
    have hsum : succ o i + succ o j ≤ cnt o := by
      rcases hij with hne | rfl
      · rw [← sum_succ o h4, ← sum_pair hne]
        exact sum_le_sum_of_subset (subset_univ _)
      · rw [succ_seven, zero_add]
        exact hs j
    rw [h.cost _ (by omega) (by omega)]
  · rw [ite_eq_right hij, ite_eq_right hij, Nat.cast_zero, zero_div, mul_zero]

theorem blend_sound (a : Fin 8) (f : Fin 8 → ℕ) :
    (blend a f : ℝ) / 3 = ∑ i, mixWeight a i * (f i : ℝ) := by
  by_cases ha : a = 3
  · subst a
    change (↑(f 1 + f 2 + f 3) : ℝ)/3 = _
    norm_num [Fin.sum_univ_eight, mixWeight]
    ring
  · simp only [blend, mixWeight, ite_eq_right ha]
    change (↑(3*f a) : ℝ)/3 = _
    simp [ite_mul]

theorem entry_sound {v : Knot} {low : Nat} {u : Units} (h : Valid v low u)
    (o : Out) (a b : Fin 8) :
    (entry u o a b : ℝ) / (9*u.den) = physical v (low/100) o a b := by
  simp only [physical, transformed, ← raw_sound h o]
  rw [show (9:ℝ) = 3*3 by norm_num, ← div_div, ← div_div]
  unfold entry
  rw [blend_sound, sum_div, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_div_assoc, blend_sound, mul_sum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem checked {s : Spec} {T : TB} {u : Units} (hs : scale s T.low u = true)
    (ht : test u T = true) : AtFloor (decodeM s) T := by
  have h := valid hs
  have ho : ∀ o : Out, o ∈ outcomes := by decide +kernel
  have hf : ∀ i : Fin 8, i ∈ coords := by decide +kernel
  intro o a b
  simp only [test, List.all_eq_true] at ht
  specialize ht o (ho o) a (hf a) b (hf b)
  have hh : entry u o a b * 100000000 ≤ 9*u.den*tabulated T o a b :=
    le_trans (le_of_eq (Nat.mul_comm _ _)) (Nat.ble_eq.mp ht)
  have pos : (0:ℝ) < u.den := by exact_mod_cast h.pos
  rw [← entry_sound h, div_le_div_iff₀ (by positivity) (by norm_num), mul_comm (tabulated T o a b : ℝ)]
  norm_num
  exact_mod_cast hh

def check (s : Spec) : List Units → List TB → Bool
  | u::w, t::ts => scale s t.low u && test u t && check s w ts
  | [], [] => true
  | _, _ => false

theorem check_sound {s : Spec} {w : List Units} {ts : List TB}
    (h : check s w ts = true) : ∀ T ∈ ts, AtFloor (decodeM s) T := by
  induction w generalizing ts with
  | nil => cases ts <;> simp_all [check]
  | cons u us ih =>
    cases ts with
    | nil => simp
    | cons t ts =>
      simp only [check, Bool.and_eq_true] at h
      intro T hT
      rcases List.mem_cons.mp hT with rfl | hT
      · exact checked h.1.1 h.1.2
      · exact ih h.2 T hT

end Reservations.Exterior.CertKernel.Mixed.ScaleCheck
