import Reservations.UltraRel

/-! ## Numerical bounds for simultaneous upper rounding -/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 2500

structure Proper (p : P5) : Prop where
  lower : p.l0+p.l1+p.l2+p.l3+p.l4 ≤ 100000000
  h0 : p.h0 ≤ 100000000
  h1 : p.h1 ≤ 100000000
  h2 : p.h2 ≤ 100000000
  h3 : p.h3 ≤ 100000000
  h4 : p.h4 ≤ 100000000

theorem proper (r : Count.Row) (h : 0 < r.total) : Proper r.bands := by
  have hhi (j : ℕ) : (100000000*r.amt j+(r.total-1))/r.total ≤ 100000000 := by
    have hle : r.amt j ≤ r.total := by unfold Count.Row.amt Count.Row.total;split_ifs <;> omega
    exact ceil_le_cap h (Nat.mul_le_mul_left _ hle)
  refine ⟨?_,hhi 0,hhi 1,hhi 2,hhi 3,hhi 4⟩
  have m := r.mass h 0
  have a (i : ℕ) (hi : i ≤ 4) := (r.bounds h i hi).1
  simp only [Nat.sub_zero, sum_range_succ, sum_range_zero, zero_add] at m
  exact_mod_cast (show ((r.bands.lo 0:ℝ)+r.bands.lo 1+r.bands.lo 2+r.bands.lo 3+
      r.bands.lo 4) ≤ 100000000 by
    linarith only [m,a 0 (by decide),a 1 (by decide),a 2 (by decide),a 3 (by decide),a 4 (by decide)])

def plus (t : ℕ) (p : P5) (m : T5) (i j : ℕ) :=
  t*100000000+((p.h0*(getN m.j0 i j-t))+(p.h1*(getN m.j1 i j-t)))+
  ((p.h2*(getN m.j2 i j-t))+(p.h3*(getN m.j3 i j-t)+p.h4*(getN m.j4 i j-t)))

def minus (t : ℕ) (p : P5) (m : T5) (i j : ℕ) :=
  (p.l0*(t-getN m.j0 i j)+p.l1*(t-getN m.j1 i j))+
  (p.l2*(t-getN m.j2 i j)+(p.l3*(t-getN m.j3 i j)+p.l4*(t-getN m.j4 i j)))

def high (t : ℕ) (p : P5) :=
  t*100000000*36+(p.h0*100000000+p.h1*100000000)+
    (p.h2*100000000+(p.h3*100000000+p.h4*100000000))

theorem minus_le {t : ℕ} {p : P5} (hp : Proper p) (m : T5) (i j : ℕ) :
    minus t p m i j ≤ plus t p m i j := by
  apply le_trans (b:=t*100000000)
  · unfold minus
    have h (x y : ℕ) := Nat.mul_le_mul_left x (Nat.sub_le t y)
    have a := Nat.mul_le_mul_right t hp.lower
    simp only [Nat.add_mul,Nat.mul_comm 100000000 t] at a
    linarith only [a,h p.l0 (getN m.j0 i j),h p.l1 (getN m.j1 i j),h p.l2 (getN m.j2 i j),h p.l3 (getN m.j3 i j),h p.l4 (getN m.j4 i j)]
  · unfold plus;omega

theorem high_bound {t : ℕ} {p : P5} (hp : Proper p) (ht : t ≤ 100000000) :
    high t p + 99999999 + 3600000000 ≤ 1000000000000000000 := by
  unfold high
  have h₀ := hp.h0
  have h₁ := hp.h1
  have h₂ := hp.h2
  have h₃ := hp.h3
  have h₄ := hp.h4
  omega

theorem entryRound (t : ℕ) {p : P5} (hp : Proper p) (m : T5)
    {i j : ℕ} (hi : i < 8) (hj : j < 8) :
    getN (meanK0 t m p) i j =
    (plus t p m i j - minus t p m i j + 99999999)/100000000 := by
  have a := mean_eq t p m ⟨i,hi⟩ ⟨j,hj⟩ (k:=0) (by decide)
  change getN (meanK0 t m p) i j = mclamp _ _ at a
  have aa : (acc t p (m.shifted ⟨i,hi⟩ ⟨j,hj⟩ 0) (5-0)).1 = plus t p m i j := by
    simp only [acc,T5.shifted,Nat.zero_add,T5.atIndex,P5.hi,plus]
    ring
  have bb : (acc t p (m.shifted ⟨i,hi⟩ ⟨j,hj⟩ 0) (5-0)).2 = minus t p m i j := by
    simp only [acc,T5.shifted,Nat.zero_add,T5.atIndex,P5.lo,minus]
    ring
  rw [a,aa,bb,mclamp,Nat.ble_eq.mpr (minus_le hp m i j)]
  rfl

end Reservations.Exterior.CertKernel.Ultra
