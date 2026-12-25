import Reservations.UltraSentinel
import Reservations.UltraBands

/-! ## Packing the mean bound without changing the integer roundoff -/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 2500

theorem plus_le {t : ℕ} (p : P5) {m : T5} {x : Pairs} (h : FiveOK t m x)
    (i j : ℕ) (hi : i < 8) (hj : j < 8) : plus t p m i j ≤ high t p := by
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.le_mul_of_pos_right _ (by decide : 0 < 36))
      (Nat.add_le_add (Nat.mul_le_mul_left _ (h.j0.cap i j hi hj))
        (Nat.mul_le_mul_left _ (h.j1.cap i j hi hj))))
    (Nat.add_le_add (Nat.mul_le_mul_left _ (h.j2.cap i j hi hj))
      (Nat.add_le_add (Nat.mul_le_mul_left _ (h.j3.cap i j hi hj))
        (Nat.mul_le_mul_left _ (h.j4.cap i j hi hj))))

def positive (t : ℕ) (p : P5) (x : Pairs) :=
  lin6 (t*100000000) (allL + 36*top) p.h0 x.u0 p.h1 x.u1 p.h2 x.u2 p.h3 x.u3 p.h4 x.u4
def negative (p : P5) (x : Pairs) :=
  lin5 p.l0 x.d0 p.l1 x.d1 p.l2 x.d2 p.l3 x.d3 p.l4 x.d4

theorem pos_eq {t : ℕ} (p : P5) {m : T5} {x : Pairs} (h : FiveOK t m x) :
    positive t p x = aug (plus t p m) (high t p) := by
  change (t*100000000*(allL+36*top)+(p.h0*x.u0+p.h1*x.u1))+
      (p.h2*x.u2+(p.h3*x.u3+p.h4*x.u4)) = _
  rw [show allL + 36*top = aug (fun _ _ => 1) 36 by rw [aug,tab_one],
    h.j0.upper,h.j1.upper,h.j2.upper,h.j3.upper,h.j4.upper]
  simp only [aug_mul, aug_add, mul_one]
  rfl

theorem neg_eq {t : ℕ} (p : P5) {m : T5} {x : Pairs} (h : FiveOK t m x) :
    negative p x = tab (minus t p m) := by
  change (p.l0*x.d0+p.l1*x.d1)+(p.l2*x.d2+(p.l3*x.d3+p.l4*x.d4)) = _
  rw [h.j0.lower,h.j1.lower,h.j2.lower,h.j3.lower,h.j4.lower]
  simp only [tab_mul,tab_add]
  rfl

theorem pad : 99999999*bnd + 3600000000*top =
    aug (fun _ _ => 99999999) (99999999+3600000000) := by
  change 99999999*(allL+top)+3600000000*top = _
  rw [Nat.mul_add, Nat.add_assoc, ← Nat.add_mul, aug_const]

def unscaled (t : ℕ) (p : P5) (m : T5) (i j : ℕ) :=
  plus t p m i j - minus t p m i j + 99999999

theorem charge_eq {t : ℕ} {p : P5} {m : T5} {x : Pairs} (hp : Proper p)
    (h : FiveOK t m x) :
    charge t p x = ((bnd*mask) &&&
      ((aug (unscaled t p m) (high t p+99999999+3600000000) * multiplier) >>> 104)) := by
  change ((bnd*mask) &&& (((positive t p x - negative p x +
    (99999999*bnd+3600000000*top))*multiplier) >>> 104)) = _
  rw [pos_eq p h, neg_eq p h, pad, aug_sub (X:=plus t p m) (Y:=minus t p m) _
    (fun i j _ _ => minus_le hp m i j),aug_add,Nat.add_assoc (high t p)]
  rfl

theorem covers_charge {t : ℕ} {p : P5} {m : T5} {x : Pairs} (hp : Proper p)
    (ht : t ≤ 100000000) (h : FiveOK t m x) :
    Covers (charge t p x) (meanK0 t m p) := by
  have hb (i j : ℕ) (hi : i < 8) (hj : j < 8) :
      unscaled t p m i j ≤ high t p + 99999999 + 3600000000 := by
    have he := plus_le p h i j hi hj
    unfold unscaled
    omega
  rw [charge_eq hp h,maskRound hb (high_bound hp ht)]
  refine ⟨(high t p+99999999+3600000000)/100000000,?_,?_⟩
  · unfold aug
    refine congrArg (fun v => v + ((high t p+99999999+3600000000)/100000000)*top) ?_
    exact tab_congr fun _ _ hi hj => (entryRound t hp m hi hj).symm
  · intro i j hi hj
    rw [entryRound t hp m hi hj]
    exact Nat.div_le_div_right (hb _ _ hi hj)

end Reservations.Exterior.CertKernel.Ultra
