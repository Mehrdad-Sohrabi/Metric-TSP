import Reservations.UltraPairDef

/-!
# A kernel comparison for each pair of precomputed packed integers

The storage of M uses the upper triangle. The word uses all 64 entries
in row-major order, with repeated cells read from the same field of M.
A separate leading digit bounds the entries of the positive part.
-/
namespace Reservations.Exterior.CertKernel.Ultra
set_option maxHeartbeats 500000
set_option maxRecDepth 9000
set_option exponentiation.threshold 20000

def pushDigit (v a : ℕ) : ℕ := Nat.add v (Nat.mul (Nat.shiftLeft 1 272) a)

def packedUp (t : ℕ) (x : M) : ℕ :=
  pushDigit (Nat.sub x.a0 t) (pushDigit (Nat.sub x.a1 t) (pushDigit (Nat.sub x.a2 t) (pushDigit (Nat.sub x.a3 t) 
    (pushDigit (Nat.sub x.a4 t) (pushDigit (Nat.sub x.a5 t) (pushDigit (Nat.sub x.a6 t) (pushDigit (Nat.sub x.a7 t) 
    (pushDigit (Nat.sub x.a1 t) (pushDigit (Nat.sub x.a8 t) (pushDigit (Nat.sub x.a9 t) (pushDigit (Nat.sub x.a10 t) 
    (pushDigit (Nat.sub x.a11 t) (pushDigit (Nat.sub x.a12 t) (pushDigit (Nat.sub x.a13 t) (pushDigit (Nat.sub x.a14 t) 
    (pushDigit (Nat.sub x.a2 t) (pushDigit (Nat.sub x.a9 t) (pushDigit (Nat.sub x.a15 t) (pushDigit (Nat.sub x.a16 t) 
    (pushDigit (Nat.sub x.a17 t) (pushDigit (Nat.sub x.a18 t) (pushDigit (Nat.sub x.a19 t) (pushDigit (Nat.sub x.a20 t) 
    (pushDigit (Nat.sub x.a3 t) (pushDigit (Nat.sub x.a10 t) (pushDigit (Nat.sub x.a16 t) (pushDigit (Nat.sub x.a21 t) 
    (pushDigit (Nat.sub x.a22 t) (pushDigit (Nat.sub x.a23 t) (pushDigit (Nat.sub x.a24 t) (pushDigit (Nat.sub x.a25 t) 
    (pushDigit (Nat.sub x.a4 t) (pushDigit (Nat.sub x.a11 t) (pushDigit (Nat.sub x.a17 t) (pushDigit (Nat.sub x.a22 t) 
    (pushDigit (Nat.sub x.a26 t) (pushDigit (Nat.sub x.a27 t) (pushDigit (Nat.sub x.a28 t) (pushDigit (Nat.sub x.a29 t) 
    (pushDigit (Nat.sub x.a5 t) (pushDigit (Nat.sub x.a12 t) (pushDigit (Nat.sub x.a18 t) (pushDigit (Nat.sub x.a23 t) 
    (pushDigit (Nat.sub x.a27 t) (pushDigit (Nat.sub x.a30 t) (pushDigit (Nat.sub x.a31 t) (pushDigit (Nat.sub x.a32 t) 
    (pushDigit (Nat.sub x.a6 t) (pushDigit (Nat.sub x.a13 t) (pushDigit (Nat.sub x.a19 t) (pushDigit (Nat.sub x.a24 t) 
    (pushDigit (Nat.sub x.a28 t) (pushDigit (Nat.sub x.a31 t) (pushDigit (Nat.sub x.a33 t) (pushDigit (Nat.sub x.a34 t) 
    (pushDigit (Nat.sub x.a7 t) (pushDigit (Nat.sub x.a14 t) (pushDigit (Nat.sub x.a20 t) (pushDigit (Nat.sub x.a25 t) 
    (pushDigit (Nat.sub x.a29 t) (pushDigit (Nat.sub x.a32 t) (pushDigit (Nat.sub x.a34 t) (pushDigit (Nat.sub x.a35 t) 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def packedDown (t : ℕ) (x : M) : ℕ :=
  pushDigit (Nat.sub t x.a0) (pushDigit (Nat.sub t x.a1) (pushDigit (Nat.sub t x.a2) (pushDigit (Nat.sub t x.a3) 
    (pushDigit (Nat.sub t x.a4) (pushDigit (Nat.sub t x.a5) (pushDigit (Nat.sub t x.a6) (pushDigit (Nat.sub t x.a7) 
    (pushDigit (Nat.sub t x.a1) (pushDigit (Nat.sub t x.a8) (pushDigit (Nat.sub t x.a9) (pushDigit (Nat.sub t x.a10) 
    (pushDigit (Nat.sub t x.a11) (pushDigit (Nat.sub t x.a12) (pushDigit (Nat.sub t x.a13) (pushDigit (Nat.sub t x.a14) 
    (pushDigit (Nat.sub t x.a2) (pushDigit (Nat.sub t x.a9) (pushDigit (Nat.sub t x.a15) (pushDigit (Nat.sub t x.a16) 
    (pushDigit (Nat.sub t x.a17) (pushDigit (Nat.sub t x.a18) (pushDigit (Nat.sub t x.a19) (pushDigit (Nat.sub t x.a20) 
    (pushDigit (Nat.sub t x.a3) (pushDigit (Nat.sub t x.a10) (pushDigit (Nat.sub t x.a16) (pushDigit (Nat.sub t x.a21) 
    (pushDigit (Nat.sub t x.a22) (pushDigit (Nat.sub t x.a23) (pushDigit (Nat.sub t x.a24) (pushDigit (Nat.sub t x.a25) 
    (pushDigit (Nat.sub t x.a4) (pushDigit (Nat.sub t x.a11) (pushDigit (Nat.sub t x.a17) (pushDigit (Nat.sub t x.a22) 
    (pushDigit (Nat.sub t x.a26) (pushDigit (Nat.sub t x.a27) (pushDigit (Nat.sub t x.a28) (pushDigit (Nat.sub t x.a29) 
    (pushDigit (Nat.sub t x.a5) (pushDigit (Nat.sub t x.a12) (pushDigit (Nat.sub t x.a18) (pushDigit (Nat.sub t x.a23) 
    (pushDigit (Nat.sub t x.a27) (pushDigit (Nat.sub t x.a30) (pushDigit (Nat.sub t x.a31) (pushDigit (Nat.sub t x.a32) 
    (pushDigit (Nat.sub t x.a6) (pushDigit (Nat.sub t x.a13) (pushDigit (Nat.sub t x.a19) (pushDigit (Nat.sub t x.a24) 
    (pushDigit (Nat.sub t x.a28) (pushDigit (Nat.sub t x.a31) (pushDigit (Nat.sub t x.a33) (pushDigit (Nat.sub t x.a34) 
    (pushDigit (Nat.sub t x.a7) (pushDigit (Nat.sub t x.a14) (pushDigit (Nat.sub t x.a20) (pushDigit (Nat.sub t x.a25) 
    (pushDigit (Nat.sub t x.a29) (pushDigit (Nat.sub t x.a32) (pushDigit (Nat.sub t x.a34) (pushDigit (Nat.sub t x.a35) 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def pairCap (t : ℕ) (x : M) : Bool :=
  Nat.ble (Nat.sub x.a0 t) 100000000 && Nat.ble (Nat.sub x.a1 t) 100000000 && Nat.ble (Nat.sub x.a2 t) 100000000 &&
  Nat.ble (Nat.sub x.a3 t) 100000000 && Nat.ble (Nat.sub x.a4 t) 100000000 && Nat.ble (Nat.sub x.a5 t) 100000000 &&
  Nat.ble (Nat.sub x.a6 t) 100000000 && Nat.ble (Nat.sub x.a7 t) 100000000 && Nat.ble (Nat.sub x.a8 t) 100000000 &&
  Nat.ble (Nat.sub x.a9 t) 100000000 && Nat.ble (Nat.sub x.a10 t) 100000000 && Nat.ble (Nat.sub x.a11 t) 100000000 &&
  Nat.ble (Nat.sub x.a12 t) 100000000 && Nat.ble (Nat.sub x.a13 t) 100000000 && Nat.ble (Nat.sub x.a14 t) 100000000 &&
  Nat.ble (Nat.sub x.a15 t) 100000000 && Nat.ble (Nat.sub x.a16 t) 100000000 && Nat.ble (Nat.sub x.a17 t) 100000000 &&
  Nat.ble (Nat.sub x.a18 t) 100000000 && Nat.ble (Nat.sub x.a19 t) 100000000 && Nat.ble (Nat.sub x.a20 t) 100000000 &&
  Nat.ble (Nat.sub x.a21 t) 100000000 && Nat.ble (Nat.sub x.a22 t) 100000000 && Nat.ble (Nat.sub x.a23 t) 100000000 &&
  Nat.ble (Nat.sub x.a24 t) 100000000 && Nat.ble (Nat.sub x.a25 t) 100000000 && Nat.ble (Nat.sub x.a26 t) 100000000 &&
  Nat.ble (Nat.sub x.a27 t) 100000000 && Nat.ble (Nat.sub x.a28 t) 100000000 && Nat.ble (Nat.sub x.a29 t) 100000000 &&
  Nat.ble (Nat.sub x.a30 t) 100000000 && Nat.ble (Nat.sub x.a31 t) 100000000 && Nat.ble (Nat.sub x.a32 t) 100000000 &&
  Nat.ble (Nat.sub x.a33 t) 100000000 && Nat.ble (Nat.sub x.a34 t) 100000000 && Nat.ble (Nat.sub x.a35 t) 100000000

def pairCheck (t : ℕ) (x : M) (u d : ℕ) : Bool :=
  pairCap t x && (Nat.beq u (Nat.add (packedUp t x) (Nat.mul 100000000 top)) &&
                 Nat.beq d (packedDown t x))

theorem packedUp_eq (t : ℕ) (x : M) : packedUp t x = tab (up t x) := by
  rfl

theorem packedDown_eq (t : ℕ) (x : M) : packedDown t x = tab (down t x) := by
  rfl

theorem cap_sound {t : ℕ} {x : M} (h : pairCap t x = true) :
    ∀ i j, i < 8 → j < 8 → up t x i j ≤ 100000000 := by
  simp only [pairCap,Bool.and_eq_true,Nat.ble_eq] at h
  intro i j hi hj
  interval_cases i <;> interval_cases j
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.2
  · exact h.2

attribute [local irreducible] packedUp packedDown pairCap tab aug top

theorem pairCheck_sound {t : ℕ} {x : M} {u d : ℕ} (h : pairCheck t x u d = true) :
    PairOK t x u d := by
  simp only [pairCheck,Bool.and_eq_true,Nat.beq_eq] at h
  refine ⟨cap_sound h.1,?_,?_⟩
  · rw [h.2.1,packedUp_eq,aug]
    rfl
  rw [h.2.2,packedDown_eq]

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.pairCheck_sound
