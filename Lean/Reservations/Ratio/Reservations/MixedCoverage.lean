import Reservations.UltraCoverage

/-! # Subdivision coverage for the mixed pressure range -/
namespace Reservations.Exterior.CertKernel.Mixed
open PanelChart Finset Ultra
set_option maxHeartbeats 1124000
set_option maxRecDepth 9500
set_option exponentiation.threshold 20000

def checkFrom (V : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (a = min 200 (140 - V))
  | a, b :: r => decide (RegularPiece V a b) && checkFrom V b r

def mixedCuts (V : ℕ) : List ℕ :=
  let u := Nat.min 200 (Nat.sub 240 (Nat.add 100 V))
  insC (Nat.sub 200 (Nat.add 100 V)) u (insC (Nat.sub 200 V) u (insC 100 u [0, u]))

def cutsOK (V : ℕ) : Bool :=
  match mixedCuts V with
  | 0 :: b :: r => checkFrom V 0 (b :: r)
  | _ => false

theorem all_cuts_ok : ∀ V : Fin 141, cutsOK V.val = true := by decide +kernel

theorem mixed_cuts_valid {E : Endpoint} (hmin : E.pmin = 200) (hmax : E.pmax = 240)
    {V : ℕ} (hV : V ≤ 140) :
    ∃ b r, bpts E V = 0 :: b :: r ∧ checkFrom V 0 (b :: r) = true := by
  have h := all_cuts_ok ⟨V,by omega⟩
  change cutsOK V = true at h
  have hp : bpts E V = mixedCuts V := by rw [bpts,hmin,hmax]; rfl
  rw [hp]
  unfold cutsOK at h
  split at h
  · rename_i b r he
    exact ⟨b,r,he,h⟩
  · contradiction

theorem pieces_at {E : Endpoint} {T : Packed} {k V A : ℕ} {p : P5} {a b : ℕ} {r : List ℕ}
    (pass : Ultra.pieces E T k V A p (a::b::r) = true)
    (ok : checkFrom V a (b::r) = true) {w d : ℝ}
    (lo : (a:ℝ) ≤ w) (hi : w ≤ (min 200 (140-V) : ℕ)) (hd : 0 ≤ d) (ht : d ≤ 100) :
    ∃ l h j t, Contains V w d l h j t ∧ leafTest E T V A p l h j t = true := by
  induction r generalizing a b with
  | _ =>
    rw [Ultra.pieces] at pass
    rw [checkFrom] at ok
    obtain ⟨block,rest⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨good,tail⟩ := Bool.and_eq_true_iff.mp ok
    have gp := of_decide_eq_true good
    by_cases hb : w ≤ (b:ℝ)
    · obtain ⟨l,h,j,t,hl,hh,_,ht',l₀,h₀,j₀,t₀,yes⟩ :=
        Ultra.blk_leaf (test := leafTest E T V A p) block lo hb (by exact_mod_cast hd : ((0 : ℕ):ℝ) ≤ d)
          (by exact_mod_cast ht : d ≤ ((100 : ℕ):ℝ))
      have lh : l ≤ h := by exact_mod_cast l₀.trans h₀
      exact ⟨l,h,j,t,⟨gp.sub hl hh lh,ht',l₀,h₀,j₀,t₀⟩,yes⟩
    · first
      | (rw [checkFrom] at tail
         have hend := of_decide_eq_true tail
         exact absurd (hend.symm ▸ hi) hb)
      | (rename_i c r ih
         exact ih rest tail (le_of_not_ge hb))

theorem law_leaf {E : Endpoint} {T : Packed} {n : Generic.Bands} {s k : ℕ} (hmin : E.pmin = 200) (hmax : E.pmax = 240)
    (pass : Ultra.lawOK E T n s k = true) (hk : 100*k+s ≤ 140) {w d : ℝ}
    (h0 : 0 ≤ w) (h1 : w ≤ 200) (h2 : w + ((100*k+s : ℕ):ℝ) ≤ 140)
    (hd : 0 ≤ d) (ht : d ≤ 100) :
    ∃ l h j t, Contains (100*k+s) w d l h j t ∧
      leafTest E T (100*k+s) (cond (Nat.beq k 0) (n.p).h0 0) (n.p) l h j t = true := by
  unfold Ultra.lawOK at pass
  have hp := pass
  obtain ⟨b,r,hb,hc⟩ := mixed_cuts_valid hmin hmax hk
  rw [hb] at hp
  have hle : w ≤ ((min 200 (140-(100*k+s)) : ℕ):ℝ) := by
    rw [Nat.cast_min, Nat.cast_sub hk]
    push_cast at h2 ⊢
    exact le_min h1 (by linarith)
  exact pieces_at hp hc (by exact_mod_cast h0) hle hd ht

end Reservations.Exterior.CertKernel.Mixed
