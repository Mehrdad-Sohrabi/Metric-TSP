import Reservations.Discount

/-!
# Pointwise bounds needed for exceptional changes

These are projections of the cell checks on the actual slot readout,
converted from the signed integer units into real errors.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1150000

structure Exceptions (L : ℕ) (C : Bool) (k : ℕ) (m p : ℝ) : Prop where
  small : L = 0 ∨ (L = 100 ∧ identical k ≠ true) → m ≤ 2/3
  B : L = 100 → k = 33 → m = 3/2
  Cpositive : L = 100 → k = 55 → 2/3 ≤ p
  Cboth : L = 100 → k = 55 → C = true → p = 2/3 ∧ m = 2/3
  childB : L/10 = 31 → k = 3343 ∨ k = 4333 → m ≤ 2/3
  childC : L/10 = 31 → k = 5565 ∨ k = 6555 → C = false → 2/3 ≤ p ∧ 1/2 ≤ m+p

theorem cell_exceptions {L : ℕ} {C n : Bool} {c : Cell} (h : validActive L C n c = true) :
    Exceptions L C c.key ((c.neg n:ℝ)/(unit:ℝ)) ((c.pos n:ℝ)/(unit:ℝ)) := by
  simp only [validActive,Bool.and_eq_true] at h
  have room := h.1.1.1.1.2
  have single := h.1.1.1.2
  have childB := h.1.2
  have childC := h.2
  have jr (hl : L = 100) :
      (c.key = 55 → 4*d ≤ c.pos n ∧ (C = true → c.pos n = 4*d ∧ c.neg n = 4*d)) ∧
      (c.key = 33 → c.neg n = cap) := by
    simp only [hl,beq_self_eq_true,Bool.true_or,ite_true,Bool.and_eq_true] at single
    constructor
    · intro hk
      have s := single.1.1.2
      simp [hk] at s
      exact ⟨s.1,fun e => s.2.resolve_left (by simp [e])⟩
    · intro hk
      have s := single.1.2
      simpa [hk] using s
  have high (hm : c.neg n + full ≤ cap) : (c.neg n:ℝ)/(unit:ℝ) ≤ 2/3 := by
    have h' : (c.neg n:ℝ)+(full:ℝ) ≤ (cap:ℝ) := by exact_mod_cast hm
    norm_num [unit,full,cap] at h' ⊢
    linarith
  have low (hp : 4*d ≤ c.pos n) : 2/3 ≤ (c.pos n:ℝ)/(unit:ℝ) := by
    have h' : 4*(d:ℝ) ≤ (c.pos n:ℝ) := by exact_mod_cast hp
    norm_num [unit,d] at h' ⊢
    linarith
  constructor
  · rintro (e|⟨e,u⟩) <;> apply high
    · simpa [e] using room
    · simpa [e,u] using room
  · intro e k
    rw [(jr e).2 k]
    norm_num [unit,cap]
  · exact fun e k => low ((jr e).1 k).1
  · intro e k g
    obtain ⟨m,p⟩ := ((jr e).1 k).2 g
    rw [m,p]
    norm_num [unit,d]
  · intro e k
    apply high
    rcases k with k|k <;> simpa [e,k] using childB
  · intro e k g
    have s : 4*d ≤ c.pos n ∧ 3*d ≤ c.neg n+c.pos n := by
      rcases k with k|k <;> simpa [e,k,g] using childC
    refine ⟨low s.1,?_⟩
    have h' : 3*(d:ℝ) ≤ (c.neg n:ℝ)+(c.pos n:ℝ) := by exact_mod_cast s.2
    norm_num [d,unit] at h' ⊢
    linarith

end Reservations.Selection
#print axioms Reservations.Selection.cell_exceptions
