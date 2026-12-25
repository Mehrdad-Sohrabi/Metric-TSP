import Reservations.TransferActivePair

/-!
# Lower certificates on the two equal-top donor panels

Each token is in half units. The four independent designations give
sixteen cases, with the prescribed opposite signs at shared owners.
The inequalities below compare that sum with an integer linear
combination of Walsh characters. At the common top the negative
terms all have mean zero. Positive terms can be kept even when
further dependencies among the five bits occur.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Joint
open Finset Parity LocalBits Signed Signed.Table Classical
set_option maxHeartbeats 3800000
set_option linter.unusedSectionVars false

inductive Pattern where
  | apart | cz | bc | bz
  deriving DecidableEq

def token (k : ℕ) :=
  if k = 44 then 1 else if k = 16 ∨ k = 61 ∨ k = 55 ∨ k = 66 ∨ k = 33 then 2 else 0

def amount (a b : ℕ) (h : F) (s : Bool) :=
  if token a = 0 ∧ token b = 0 ∧ h = 0 ∧ s = true then 2 else min (token a + token b) 2

def step (c z H K T : F) (u l r s : Bool) :=
  amount (10 * digit c H l + digit c (c+z) u)
    (10 * digit z K r + digit z (c+z) (!u)) T s

def each (p : Pattern) (c z H K T : F) (u l r s : Bool) :=
  step c z H K T u l (if p = .cz then !l else r)
    (if p = .bc then !l else if p = .bz then !r else s)

def both (f : Bool → ℕ) := f true + f false

def raw (p : Pattern) (c z H K T : F) :=
  both fun s => both fun r => both fun l => both fun u => each p c z H K T u l r s

def sign (a : F) : ℤ := if a = 0 then 1 else -1

def poly {V R : Type} [Add V] [Ring R] (p : Pattern) (f : V → R) (c z H K T : V) : R :=
  match p with
  | .apart =>
    272 + 40*f c + 40*f z + 48*f (c+z) + 32*f H + 8*f (c+H) + 32*f K + 8*f (z+K) +
    8*f (c+H+K) + 8*f (z+H+K) + 80*f T + 16*f (z+H+T) + 16*f (c+K+T) -
    (40*f (z+H) + 16*f (c+z+H) + 40*f (c+K) + 16*f (c+z+K) +
      16*f (c+z+T) + 16*f (H+T) + 16*f (K+T))
  | .cz => 224 + 96*f (c+z) + 96*f T - 32*f (c+z+T)
  | .bc => 288 + 192*f c + 32*f K - 64*f (c+K)
  | .bz => 288 + 192*f z + 32*f H - 64*f (z+H)

theorem apart : ∀ c z H K T : F, poly .apart sign c z H K T ≤ 16*(raw .apart c z H K T : ℤ) := by
  decide +kernel

theorem pair_cz : ∀ c z T : F,
    poly .cz sign c z (c+z) (c+z) T ≤ 16*(raw .cz c z (c+z) (c+z) T : ℤ) := by
  decide +kernel

theorem pair_bc : ∀ c z K : F,
    poly .bc sign c z c K c ≤ 16*(raw .bc c z c K c : ℤ) := by
  decide +kernel

theorem pair_bz : ∀ c z H : F,
    poly .bz sign c z H z z ≤ 16*(raw .bz c z H z z : ℤ) := by
  decide +kernel

theorem token_zero : ∀ c H G : F, ∀ l u : Bool,
    token (10*digit c H l + digit c G u) = 0 → ¬protectedPair 100 (10*digit c H l + digit c G u) := by
  unfold protectedPair
  decide +kernel

theorem token_bound (v : F) (t : Bool) (k : ℕ) :
    (token k : ℝ) ≤ 2*tableSource .l100 ⟨v,0,t,k⟩ := by
  by_cases hit : k = 16 ∨ k = 61 ∨ k = 55 ∨ k = 66 ∨ k = 33 ∨ k = 44
  · rcases binary v with rfl|rfl
    · rw [table_C_probe]
      have bound : (token k : ℤ) * 50000000000 ≤ 2*probe .l100 t k := by
        rcases hit with rfl|rfl|rfl|rfl|rfl|rfl <;> cases t <;> decide +kernel
      rw [← mul_div_assoc,le_div_iff₀ (by norm_num)]
      exact_mod_cast bound
    rw [table_B_probeB]
    have bound : (token k : ℤ) * 50000000000 ≤ 2*probeB .l100 t k := by
      rcases hit with rfl|rfl|rfl|rfl|rfl|rfl <;> cases t <;> decide +kernel
    rw [← mul_div_assoc,le_div_iff₀ (by norm_num)]
    exact_mod_cast bound
  push Not at hit
  have val : token k = 0 := by simp [token,hit]
  rw [val,Nat.cast_zero]
  exact mul_nonneg (by norm_num) (tableSource_range _ _).1

end Reservations.Selection.System.Transfer.Joint
#print axioms Reservations.Selection.System.Transfer.Joint.apart
#print axioms Reservations.Selection.System.Transfer.Joint.token_bound
