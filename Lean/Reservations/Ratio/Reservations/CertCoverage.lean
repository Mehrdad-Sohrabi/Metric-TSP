import Reservations.CertSubdivision

/-!
# Whole-law coverage for the nonmixed integer checker

The shifts k are fully quantified. The breakpoints for each possible
integer V in [0,300] are verified in the kernel. This includes duplicated
breakpoints and intervals consisting of a single point.
-/

namespace Reservations.Exterior.CertKernel
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- All intervals use integer hundredths. No interval crosses the breakpoints
of the price, the total mass or the two ordered trial probabilities. -/
def RegularPiece (V a b : ℕ) : Prop :=
  a ≤ b ∧ b ≤ 200 ∧ (b ≤ 100 ∨ 100 ≤ a) ∧
  (V+b ≤ 100 ∨ 100 ≤ V+a) ∧ (V+b ≤ 200 ∨ 200 ≤ V+a)

instance (V a b : ℕ) : Decidable (RegularPiece V a b) := by
  unfold RegularPiece
  infer_instance

def checkFrom (V : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (a = min 200 (300 - V))
  | a, b :: r => decide (RegularPiece V a b) && checkFrom V b r

def nonmixedCuts (V : ℕ) : List ℕ :=
  let u := Nat.min 200 (Nat.sub 400 (Nat.add 100 V))
  insC (Nat.sub 200 (Nat.add 100 V)) u (insC (Nat.sub 200 V) u (insC 100 u [0, u]))

def cutsOK (V : ℕ) : Bool :=
  match nonmixedCuts V with
  | 0 :: b :: r => checkFrom V 0 (b :: r)
  | _ => false

theorem all_cuts_ok : ∀ V : Fin 301, cutsOK V.val = true := by decide +kernel

theorem nonmixed_cuts_valid {E : Endpoint} (hmin : E.pmin = 200) (hmax : E.pmax = 400)
    {V : ℕ} (hV : V ≤ 300) :
    ∃ b r, bpts E V = 0 :: b :: r ∧ checkFrom V 0 (b :: r) = true := by
  have h := all_cuts_ok ⟨V,by omega⟩
  change cutsOK V = true at h
  have hp : bpts E V = nonmixedCuts V := by rw [bpts,hmin,hmax]; rfl
  rw [hp]
  unfold cutsOK at h
  split at h
  · rename_i b r he
    exact ⟨b,r,he,h⟩
  · contradiction

theorem RegularPiece.sub {V a b l u : ℕ} (h : RegularPiece V a b)
    (ha : a ≤ l) (hb : u ≤ b) (hle : l ≤ u) : RegularPiece V l u := by
  unfold RegularPiece at h ⊢
  omega

structure Contains (V : ℕ) (w d : ℝ) (l h j t : ℕ) : Prop where
  piece : RegularPiece V l h
  upper : t ≤ 100
  wlo : (l:ℝ) ≤ w
  whi : w ≤ h
  dlo : (j:ℝ) ≤ d
  dhi : d ≤ t

theorem pieces_at {E : Endpoint} {k V A : ℕ} {p : P5} {a b : ℕ} {r : List ℕ}
    (pass : pieces E k V A p (a::b::r) = true)
    (ok : checkFrom V a (b::r) = true) {w d : ℝ}
    (lo : (a:ℝ) ≤ w) (hi : w ≤ (min 200 (300-V) : ℕ)) (hd : 0 ≤ d) (ht : d ≤ 100) :
    ∃ l h j t, Contains V w d l h j t ∧ testLeaf E k V A p l h j t = true := by
  induction r generalizing a b with
  | _ =>
    rw [pieces] at pass
    rw [checkFrom] at ok
    obtain ⟨block,rest⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨good,tail⟩ := Bool.and_eq_true_iff.mp ok
    have gp := of_decide_eq_true good
    by_cases hb : w ≤ (b:ℝ)
    · obtain ⟨l,h,j,t,hl,hh,_,ht',l₀,h₀,j₀,t₀,yes⟩ :=
        blk_leaf block lo hb (by exact_mod_cast hd : ((0 : ℕ):ℝ) ≤ d)
          (by exact_mod_cast ht : d ≤ ((100 : ℕ):ℝ))
      have lh : l ≤ h := by exact_mod_cast l₀.trans h₀
      exact ⟨l,h,j,t,⟨gp.sub hl hh lh,ht',l₀,h₀,j₀,t₀⟩,yes⟩
    · first
      | (rw [checkFrom] at tail
         have hend := of_decide_eq_true tail
         exact absurd (hend.symm ▸ hi) hb)
      | (rename_i c r ih
         exact ih rest tail (le_of_not_ge hb))

/-- For every admissible shift and every point of its (w,d)-domain, a
successful law check provides a successful individual box containing it. -/
theorem law_leaf {E : Endpoint} {n s k : ℕ} (hmin : E.pmin = 200) (hmax : E.pmax = 400)
    (pass : lawOK E n s = true) (hk : 100*k+s ≤ 300) {w d : ℝ}
    (h0 : 0 ≤ w) (h1 : w ≤ 200) (h2 : w + ((100*k+s : ℕ):ℝ) ≤ 300)
    (hd : 0 ≤ d) (ht : d ≤ 100) :
    ∃ l h j t, Contains (100*k+s) w d l h j t ∧
      testLeaf E k (100*k+s) (cond (Nat.beq k 0) (probs n s).h0 0) (probs n s) l h j t = true := by
  have ok := (Bool.and_eq_true_iff.mp pass).2
  have hp := kloop_at ok (Nat.zero_le k) (by omega)
  obtain ⟨b,r,hb,hc⟩ := nonmixed_cuts_valid hmin hmax hk
  rw [hb] at hp
  have hle : w ≤ ((min 200 (300-(100*k+s)) : ℕ):ℝ) := by
    rw [Nat.cast_min, Nat.cast_sub hk]
    push_cast at h2 ⊢
    exact le_min h1 (by linarith)
  exact pieces_at hp hc (by exact_mod_cast h0) hle hd ht

end Reservations.Exterior.CertKernel
