import Reservations.UltraRel
import Reservations.UltraChain

/-! ## Soundness of an unrounded Bernstein control -/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset CopoSquare
set_option maxHeartbeats 1000000
set_option maxRecDepth 2500
set_option exponentiation.threshold 18000

theorem top_eq : top = R^64 := by decide +kernel
theorem top_pow : top = 2^17408 := by decide +kernel

theorem covers_low {x : ℕ} {m : M} (hx : Covers x m) (hq : x / top ≤ tiny) :
    Small (getN m) ∧ x - (x/top)*top = tab (getN m) := by
  obtain ⟨q,rfl,h⟩ := hx
  rw [Nat.add_mul_div_right _ _ (by decide +kernel : 0 < top)] at *
  have a : Small (getN m) := by
    intro i j hi hj
    exact (h i j hi hj).trans ((Nat.le_add_left ..).trans hq)
  refine ⟨a,?_⟩
  have he : tab (getN m) < top := top_eq.symm ▸
    tab_lt (X:=getN m) (fun i j hi hj => (a i j hi hj).trans_lt (by decide))
  rw [Nat.div_eq_of_lt he,zero_add,Nat.add_sub_cancel]

theorem rnd_parts {p s n d e : ℕ} (h : rnd p s n d e = true) :
    s + e*d ≤ p ∧ n/top ≤ tiny ∧ p-(s+e*d) ≤ tiny ∧
      (dd (p-(s+e*d)) (n-(n/top)*top) = true ∨
       pivot0 (p-(s+e*d)) (n-(n/top)*top) = true) := by
  unfold rnd at h
  obtain ⟨hab,hc⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hab
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp ha
  have i : n >>> 17408 = n / top := by rw [Nat.shiftRight_eq_div_pow,top_pow]
  have j : (n >>> 17408) <<< 17408 = (n/top)*top := by rw [i,Nat.shiftLeft_eq,top_pow]
  rw [← j,← i]
  exact ⟨Nat.ble_eq.mp hx,Nat.ble_eq.mp hy,Nat.ble_eq.mp hb,Bool.or_eq_true_iff.mp hc⟩

theorem raw_sound : RawSound := by
  intro n m p s d e hx pass
  obtain ⟨h₀,h₁,h₂,h₃⟩ := rnd_parts pass
  obtain ⟨h,eql⟩ := covers_low hx h₁
  rw [eql] at h₃
  have hs : Sym (getN m) := fun i j _ _ => getN_symm m i j
  have hp : Copos (form (getN m) (p-(s+e*d)) 0 8) := by
    rcases h₃ with a|a
    · exact dd_sound h hs h₂ a
    · exact pivot0_sound h₂ (by simpa [Within, Small] using h) hs a
  convert hp using 1
  funext i j
  simp only [form, Nat.zero_add,Nat.cast_sub h₀,Nat.cast_add,Nat.cast_mul]
  ring

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.raw_sound
