import Reservations.UltraSquares
import Reservations.UltraUpdate

/-! ## Justification of a single packed Schur step -/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset CopoSquare
set_option maxHeartbeats 700000
set_option maxRecDepth 2300
set_option exponentiation.threshold 300

def Within (t : ℕ) (X : Grid) := ∀ i j, i < 8 → j < 8 → X i j ≤ (2*t+1)*tiny
def loss (t p : ℕ) (X : Grid) (i : ℕ) := if t < i then X t i-p else 0
def delta (t p : ℕ) (X : Grid) := p-X t t
def changeGrid (t p : ℕ) (X : Grid) : Grid :=
  fun i j => X i j + bump (delta t p X) (loss t p X i) (loss t p X j)
def Cap (t p : ℕ) (X : Grid) :=
  ∀ i, i < 8 → loss t p X i * loss t p X i ≤ p * delta t p X

theorem within_band {t : ℕ} {X : Grid} (ht : t < 8) (h : Within t X) : Bounded X band := by
  intro i j hi hj
  exact lt_of_le_of_lt (h i j hi hj) (lt_of_le_of_lt
    (Nat.mul_le_mul_right tiny (show 2*t+1 ≤ 15 by omega)) (by decide))

theorem within_change {t p : ℕ} {X : Grid} (hp : p ≤ tiny) (h : Within t X) (hc : Cap t p X) :
    Within (t+1) (changeGrid t p X) := by
  intro i j hi hj
  have a := bump_le hp (show delta t p X ≤ p from Nat.sub_le ..) (hc i hi) (hc j hj)
  unfold changeGrid
  have hx := h i j hi hj
  refine (Nat.add_le_add hx (a.trans (Nat.mul_le_mul_left 2 hp))).trans ?_
  exact le_of_eq (by ring)

theorem sym_change {t p : ℕ} {X : Grid} (hs : Sym X) : Sym (changeGrid t p X) := by
  intro i j hi hj
  unfold changeGrid bump
  rw [hs i j hi hj,Nat.mul_comm (loss t p X i) (loss t p X j)]

theorem loss_le {t p i : ℕ} {X : Grid} (hi : t < i) :
    -(loss t p X i : ℝ) ≤ (p:ℝ) - X t i := by
  have h : (X t i:ℝ) ≤ (p:ℝ) + (loss t p X i : ℝ) := by
    exact_mod_cast (show X t i ≤ p + loss t p X i by rw [loss,ite_eq_left hi];omega)
  linarith only [h]

theorem loss_product {t p i j : ℕ} {X : Grid} (hi : i < 8) (_hj : j < 8) (hc : Cap t p X) :
    loss t p X i * loss t p X j ≤ delta t p X *
      bump (delta t p X) (loss t p X i) (loss t p X j) := by
  rcases Nat.eq_zero_or_pos (delta t p X) with h|h
  · have a := hc i hi
    rw [h,mul_zero] at a
    have hi' : loss t p X i = 0 := by nlinarith only [a]
    rw [hi',zero_mul];exact Nat.zero_le _
  · exact bump_ge _ _ h

theorem step_sound {t p n : ℕ} {X : Grid} (ht : t+n=7)
    (hs : Sym X) (hd : X t t ≤ p) (hc : Cap t p X)
    (hnext : Copos (form (changeGrid t p X) p (t+1) n)) :
    Copos (form X p t (n+1)) := by
  let v (i : Fin n) : ℝ := loss t p X (t+1+i)
  refine copos_step _ v (form (changeGrid t p X) p (t+1) n) ?_ ?_ ?_ ?_ ?_ ?_ hnext
  · simp only [form,Fin.val_zero,Nat.add_zero]
    exact sub_nonneg.mpr (by exact_mod_cast hd)
  · intro i;exact Nat.cast_nonneg _
  · intro i
    simp only [form,Fin.val_zero,Nat.add_zero,Fin.val_succ, ←Nat.add_assoc]
    rw [show t + i.val + 1 = t+1+i by omega]
    exact loss_le (by omega)
  · intro i
    simp only [form,Fin.val_zero,Nat.add_zero,Fin.val_succ, ←Nat.add_assoc]
    rw [show t + i.val + 1 = t+1+i by omega,hs _ t (by omega) (by omega)]
    exact loss_le (by omega)
  · intro i j
    simp only [form,changeGrid,Fin.val_succ, ←Nat.add_assoc,Nat.cast_add]
    rw [show t + i.val + 1 = t+1+i by omega,show t + j.val + 1 = t+1+j by omega]
    exact sub_le_sub_left (le_add_of_nonneg_right (Nat.cast_nonneg _)) _
  · intro i j
    have a := loss_product (t:=t) (p:=p) (X:=X)
      (i:=t+1+i) (j:=t+1+j) (by omega) (by omega) hc
    have b : (loss t p X (t+1+i):ℝ) * loss t p X (t+1+j) ≤
        (delta t p X : ℝ) * bump (delta t p X) (loss t p X (t+1+i)) (loss t p X (t+1+j)) := by
      exact_mod_cast a
    rw [show (delta t p X : ℝ) = (p:ℝ)-X t t from Nat.cast_sub hd] at b
    simp only [form,v,changeGrid,Fin.val_zero,Nat.add_zero,Fin.val_succ, ←Nat.add_assoc,Nat.cast_add]
    rw [show t + i.val + 1 = t+1+i by omega,show t + j.val + 1 = t+1+j by omega]
    linarith only [b]

end Reservations.Exterior.CertKernel.Ultra
