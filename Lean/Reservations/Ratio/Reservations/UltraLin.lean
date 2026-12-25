import Reservations.UltraRel

/-!
# Packed linear combinations for the Bernstein control matrices

An upper bound accompanies every matrix. All operations are exact on
the full integer. Individual digits need only be recovered at the final
test, when its upper bound is checked.
-/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset
set_option maxHeartbeats 300000
set_option exponentiation.threshold 20000
attribute [local irreducible] tab top getN
set_option maxRecDepth 6000

def Encloses (n : ℕ) (X : Grid) : Prop :=
  ∃ q : ℕ, n = tab X + q*top ∧ ∀ i j : ℕ, i < 8 → j < 8 → X i j ≤ q

theorem Encloses.add {n m : ℕ} {X Y : Grid} (h : Encloses n X) (g : Encloses m Y) :
    Encloses (n+m) (fun i j => X i j + Y i j) := by
  obtain ⟨q,rfl,hq⟩ := h
  obtain ⟨r,rfl,hr⟩ := g
  refine ⟨q+r,?_,fun i j hi hj => Nat.add_le_add (hq i j hi hj) (hr i j hi hj)⟩
  rw [← tab_add,add_mul]
  exact Nat.add_add_add_comm _ _ _ _

theorem Encloses.scale {n : ℕ} {X : Grid} (h : Encloses n X) (c : ℕ) :
    Encloses (c*n) (fun i j => c * X i j) := by
  obtain ⟨q,rfl,hq⟩ := h
  exact ⟨c*q,by rw [mul_add,tab_mul,mul_assoc],fun i j hi hj => Nat.mul_le_mul_left c (hq i j hi hj)⟩

theorem Encloses.toCover {n : ℕ} {X : Grid} {m : M} (h : Encloses n X)
    (eq : ∀ i j : Fin 8, getN m i j = X i j) : Covers n m := by
  obtain ⟨q,rfl,hq⟩ := h
  have he (i j : ℕ) (hi : i < 8) (hj : j < 8) : getN m i j = X i j :=
    eq ⟨i,hi⟩ ⟨j,hj⟩
  exact ⟨q,by rw [tab_congr he],fun i j hi hj => (he i j hi hj).trans_le (hq i j hi hj)⟩

theorem Covers.grid {n : ℕ} {m : M} (h : Covers n m) : Encloses n (getN m) := h

theorem Covers.lin1 (c0 : ℕ) {x0 : ℕ} {m0 : M}
    (h0 : Covers x0 m0) :
    Covers (Ultra.lin1 c0 x0) (CertKernel.lin1 c0 m0) := by
  refine (h0.grid.scale c0).toCover ?_
  intro i j
  simp only [getN_lin1]

theorem Covers.lin2 (c0 c1 : ℕ) {x0 x1 : ℕ} {m0 m1 : M}
    (h0 : Covers x0 m0) (h1 : Covers x1 m1) :
    Covers (Ultra.lin2 c0 x0 c1 x1) (CertKernel.lin2 c0 m0 c1 m1) := by
  refine ((h0.grid.scale c0).add (h1.grid.scale c1)).toCover ?_
  intro i j
  simp only [getN_lin2]

theorem Covers.lin3 (c0 c1 c2 : ℕ) {x0 x1 x2 : ℕ} {m0 m1 m2 : M}
    (h0 : Covers x0 m0) (h1 : Covers x1 m1) (h2 : Covers x2 m2) :
    Covers (Ultra.lin3 c0 x0 c1 x1 c2 x2) (CertKernel.lin3 c0 m0 c1 m1 c2 m2) := by
  refine ((h0.grid.scale c0).add ((h1.grid.scale c1).add (h2.grid.scale c2))).toCover ?_
  intro i j
  simp only [getN_lin3,Nat.add_assoc]

theorem Covers.lin4 (c0 c1 c2 c3 : ℕ) {x0 x1 x2 x3 : ℕ} {m0 m1 m2 m3 : M}
    (h0 : Covers x0 m0) (h1 : Covers x1 m1) (h2 : Covers x2 m2) (h3 : Covers x3 m3) :
    Covers (Ultra.lin4 c0 x0 c1 x1 c2 x2 c3 x3) (CertKernel.lin4 c0 m0 c1 m1 c2 m2 c3 m3) := by
  refine (((h0.grid.scale c0).add (h1.grid.scale c1)).add ((h2.grid.scale c2).add (h3.grid.scale c3))).toCover ?_
  intro i j
  simp only [getN_lin4,Nat.add_assoc]

theorem Covers.lin5 (c0 c1 c2 c3 c4 : ℕ) {x0 x1 x2 x3 x4 : ℕ} {m0 m1 m2 m3 m4 : M}
    (h0 : Covers x0 m0) (h1 : Covers x1 m1) (h2 : Covers x2 m2) (h3 : Covers x3 m3) (h4 : Covers x4 m4) :
    Covers (Ultra.lin5 c0 x0 c1 x1 c2 x2 c3 x3 c4 x4) (CertKernel.lin5 c0 m0 c1 m1 c2 m2 c3 m3 c4 m4) := by
  refine (((h0.grid.scale c0).add (h1.grid.scale c1)).add ((h2.grid.scale c2).add ((h3.grid.scale c3).add (h4.grid.scale c4)))).toCover ?_
  intro i j
  simp only [getN_lin5,Nat.add_assoc]

theorem Covers.lin6 (c0 c1 c2 c3 c4 c5 : ℕ) {x0 x1 x2 x3 x4 x5 : ℕ} {m0 m1 m2 m3 m4 m5 : M}
    (h0 : Covers x0 m0) (h1 : Covers x1 m1) (h2 : Covers x2 m2) (h3 : Covers x3 m3) (h4 : Covers x4 m4) (h5 : Covers x5 m5) :
    Covers (Ultra.lin6 c0 x0 c1 x1 c2 x2 c3 x3 c4 x4 c5 x5) (CertKernel.lin6 c0 m0 c1 m1 c2 m2 c3 m3 c4 m4 c5 m5) := by
  refine (((h0.grid.scale c0).add ((h1.grid.scale c1).add (h2.grid.scale c2))).add ((h3.grid.scale c3).add ((h4.grid.scale c4).add (h5.grid.scale c5)))).toCover ?_
  intro i j
  simp only [getN_lin6,Nat.add_assoc]

theorem Covers.add2 {x0 x1 : ℕ} {m0 m1 : M}
    (h0 : Covers x0 m0) (h1 : Covers x1 m1) :
    Covers (Ultra.add2 x0 x1) (CertKernel.add2 m0 m1) := by
  refine (h0.grid.add h1.grid).toCover ?_
  intro i j
  simp only [getN_add2]

theorem Covers.add3 {x0 x1 x2 : ℕ} {m0 m1 m2 : M}
    (h0 : Covers x0 m0) (h1 : Covers x1 m1) (h2 : Covers x2 m2) :
    Covers (Ultra.add3 x0 x1 x2) (CertKernel.add3 m0 m1 m2) := by
  refine (h0.grid.add (h1.grid.add h2.grid)).toCover ?_
  intro i j
  simp only [getN_add3,Nat.add_assoc]

theorem Covers.add4 {x0 x1 x2 x3 : ℕ} {m0 m1 m2 m3 : M}
    (h0 : Covers x0 m0) (h1 : Covers x1 m1) (h2 : Covers x2 m2) (h3 : Covers x3 m3) :
    Covers (Ultra.add4 x0 x1 x2 x3) (CertKernel.add4 m0 m1 m2 m3) := by
  refine ((h0.grid.add h1.grid).add (h2.grid.add h3.grid)).toCover ?_
  intro i j
  simp only [getN_add4,Nat.add_assoc]

end Reservations.Exterior.CertKernel.Ultra
