import Reservations.CertKernel
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Coverage of the kernel's recursively split boxes

Only a positive Boolean verdict is used. The subdivision depth may be
arbitrary. When the algorithm subdivides instead of verifying a box,
both halves must pass. Every point of the original closed box therefore
lies in a descendant with a successful integer trial.
-/
namespace Reservations.Exterior.CertKernel
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def chargedTable (E : Endpoint) (V l t : ℕ) : TB :=
  pick (100 + (V+l) - (t+1)) E.tab0 E.tabs

def testLeaf (E : Endpoint) (k V A : ℕ) (p : P5) (l h d t : ℕ) : Bool :=
  trial V A l h d t (Nat.blt (V+l) E.lowT)
    (Hf E (Nat.max E.pmin (100+(V+l)))) (Hf E (Nat.max E.pmin (100+(V+h))))
    E.e1 E.e2 E.pmin (emK k (chargedTable E V l t) p)

/-- The three possible ways a nonempty recursive call succeeds. -/
theorem blk_cases {E : Endpoint} {k V A : ℕ} {p : P5} {f l h d t : ℕ}
    (pass : blk E k V A p (f+1) l h d t = true) :
    testLeaf E k V A p l h d t = true ∨
    (blk E k V A p f l ((h+l)/2) d t = true ∧ blk E k V A p f ((h+l)/2) h d t = true) ∨
    (blk E k V A p f l h d ((t+d)/2) = true ∧ blk E k V A p f l h ((t+d)/2) t = true) := by
  rw [blk] at pass
  unfold testLeaf chargedTable
  cases he : pick (Nat.sub (Nat.add 100 (Nat.add V l)) (Nat.add t 1)) E.tab0 E.tabs with
  | mk lw tl x0 x1 x2 x3 x4 x5 x6 x7 =>
    rw [he] at pass
    cases hq : emK k (TB.mk lw tl x0 x1 x2 x3 x4 x5 x6 x7) p with
    | mk f0 f1 f2 f3 f4 f5 f6 f7 =>
      simp only [hq] at pass
      split at pass
      · left; assumption
      · right
        split at pass
        · contradiction
        · split at pass
          · exact Or.inl (Bool.and_eq_true_iff.mp pass)
          · exact Or.inr (Bool.and_eq_true_iff.mp pass)

theorem blk_leaf {E : Endpoint} {k V A : ℕ} {p : P5} {f l h d t : ℕ}
    (pass : blk E k V A p f l h d t = true)
    {w r : ℝ} (hl : (l:ℝ) ≤ w) (hh : w ≤ h) (hd : (d:ℝ) ≤ r) (ht : r ≤ t) :
    ∃ l' h' d' t' : ℕ, l ≤ l' ∧ h' ≤ h ∧ d ≤ d' ∧ t' ≤ t ∧
      (l':ℝ) ≤ w ∧ w ≤ h' ∧ (d':ℝ) ≤ r ∧ r ≤ t' ∧ testLeaf E k V A p l' h' d' t' = true := by
  induction f generalizing l h d t with
  | zero => simp [blk] at pass
  | succ f ih =>
    have hd' : d ≤ t := by exact_mod_cast hd.trans ht
    have hl' : l ≤ h := by exact_mod_cast hl.trans hh
    rcases blk_cases pass with hit | ⟨left,right⟩ | ⟨below,above⟩
    · exact ⟨l,h,d,t,le_rfl,le_rfl,le_rfl,le_rfl,hl,hh,hd,ht,hit⟩
    · rcases le_total w (((h+l)/2:ℕ) : ℝ) with hw|hw
      · obtain ⟨a,b,c,e,ha,hb,hc,he,rest⟩ := ih left hl hw hd ht
        exact ⟨a,b,c,e,ha,by omega,hc,he,rest⟩
      · obtain ⟨a,b,c,e,ha,hb,hc,he,rest⟩ := ih right hw hh hd ht
        exact ⟨a,b,c,e,by omega,hb,hc,he,rest⟩
    · rcases le_total r (((t+d)/2:ℕ) : ℝ) with hr|hr
      · obtain ⟨a,b,c,e,ha,hb,hc,he,rest⟩ := ih below hl hh hd hr
        exact ⟨a,b,c,e,ha,hb,hc,by omega,rest⟩
      · obtain ⟨a,b,c,e,ha,hb,hc,he,rest⟩ := ih above hl hh hr ht
        exact ⟨a,b,c,e,ha,hb,by omega,he,rest⟩

/-- The ordered shift loop verifies every integer shift in range. -/
theorem kloop_at {E : Endpoint} {s : ℕ} {p : P5} {f j k : ℕ}
    (pass : kloop E s p f j = true) (hj : j ≤ k) (hk : 100 * (k+1) + s ≤ E.pmax) :
    pieces E k (100*k+s) (cond (Nat.beq k 0) p.h0 0) p (bpts E (100*k+s)) = true := by
  induction f generalizing j with
  | zero => simp [kloop] at pass
  | succ f ih =>
    have he : Nat.ble (Nat.add (Nat.mul 100 (Nat.add j 1)) s) E.pmax = true := by
      rw [Nat.ble_eq]
      change 100*(j+1)+s ≤ E.pmax
      omega
    rw [kloop,he] at pass
    have pp := Bool.and_eq_true_iff.mp pass
    rcases hj.eq_or_lt with rfl|hj
    · exact pp.1
    · exact ih pp.2 (by change j+1 ≤ k; omega)

end Reservations.Exterior.CertKernel
