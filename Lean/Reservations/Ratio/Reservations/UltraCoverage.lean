import Reservations.UltraTrial

/-!
# Coverage of the recursive packed checker

A successful subdivision covers each point of the original rectangle
by a successful packed leaf. This holds for any depth and includes
degenerate intervals and duplicate breakpoints. The resulting box
uses the original coordinates of the integer checker.
-/
namespace Reservations.Exterior.CertKernel.Ultra
open PanelChart Finset
set_option maxHeartbeats 190000
set_option maxRecDepth 9500
set_option exponentiation.threshold 20000

/-- The three possible ways a nonempty recursive call succeeds. -/
theorem blk_cases {test : ℕ → ℕ → ℕ → ℕ → Bool} {f l h d t : ℕ}
    (pass : blkAux test (f+1) l h d t = true) :
    test l h d t = true ∨
    (blkAux test f l ((h+l)/2) d t = true ∧ blkAux test f ((h+l)/2) h d t = true) ∨
    (blkAux test f l h d ((t+d)/2) = true ∧ blkAux test f l h ((t+d)/2) t = true) := by
  rw [blkAux] at pass
  split at pass
  · left; assumption
  · right
    split at pass
    · contradiction
    · split at pass
      · exact Or.inl (Bool.and_eq_true_iff.mp pass)
      · exact Or.inr (Bool.and_eq_true_iff.mp pass)

theorem blk_leaf {test : ℕ → ℕ → ℕ → ℕ → Bool} {f l h d t : ℕ}
    (pass : blkAux test f l h d t = true)
    {w r : ℝ} (hl : (l:ℝ) ≤ w) (hh : w ≤ h) (hd : (d:ℝ) ≤ r) (ht : r ≤ t) :
    ∃ l' h' d' t' : ℕ, l ≤ l' ∧ h' ≤ h ∧ d ≤ d' ∧ t' ≤ t ∧
      (l':ℝ) ≤ w ∧ w ≤ h' ∧ (d':ℝ) ≤ r ∧ r ≤ t' ∧ test l' h' d' t' = true := by
  induction f generalizing l h d t with
  | zero => simp [blkAux] at pass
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

theorem pieces_at {E : Endpoint} {T : Packed} {k V A : ℕ} {p : P5} {a b : ℕ} {r : List ℕ}
    (pass : pieces E T k V A p (a::b::r) = true)
    (ok : checkFrom V a (b::r) = true) {w d : ℝ}
    (lo : (a:ℝ) ≤ w) (hi : w ≤ (min 200 (300-V) : ℕ)) (hd : 0 ≤ d) (ht : d ≤ 100) :
    ∃ l h j t, Contains V w d l h j t ∧ leafTest E T V A p l h j t = true := by
  induction r generalizing a b with
  | _ =>
    rw [pieces] at pass
    rw [checkFrom] at ok
    obtain ⟨block,rest⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨good,tail⟩ := Bool.and_eq_true_iff.mp ok
    have gp := of_decide_eq_true good
    by_cases hb : w ≤ (b:ℝ)
    · obtain ⟨l,h,j,t,hl,hh,_,ht',l₀,h₀,j₀,t₀,yes⟩ :=
        blk_leaf (test := leafTest E T V A p) block lo hb (by exact_mod_cast hd : ((0 : ℕ):ℝ) ≤ d)
          (by exact_mod_cast ht : d ≤ ((100 : ℕ):ℝ))
      have lh : l ≤ h := by exact_mod_cast l₀.trans h₀
      exact ⟨l,h,j,t,⟨gp.sub hl hh lh,ht',l₀,h₀,j₀,t₀⟩,yes⟩
    · first
      | (rw [checkFrom] at tail
         have hend := of_decide_eq_true tail
         exact absurd (hend.symm ▸ hi) hb)
      | (rename_i c r ih
         exact ih rest tail (le_of_not_ge hb))

def lawOK (E : Endpoint) (T : Packed) (n : Generic.Bands) (s k : ℕ) :=
  pieces E T k (100*k+s) (cond (Nat.beq k 0) n.p.h0 0) n.p (bpts E (100*k+s))

theorem law_leaf {E : Endpoint} {T : Packed} {n : Generic.Bands} {s k : ℕ} (hmin : E.pmin = 200) (hmax : E.pmax = 400)
    (pass : lawOK E T n s k = true) (hk : 100*k+s ≤ 300) {w d : ℝ}
    (h0 : 0 ≤ w) (h1 : w ≤ 200) (h2 : w + ((100*k+s : ℕ):ℝ) ≤ 300)
    (hd : 0 ≤ d) (ht : d ≤ 100) :
    ∃ l h j t, Contains (100*k+s) w d l h j t ∧
      leafTest E T (100*k+s) (cond (Nat.beq k 0) (n.p).h0 0) (n.p) l h j t = true := by
  unfold lawOK at pass
  have hp := pass
  obtain ⟨b,r,hb,hc⟩ := nonmixed_cuts_valid hmin hmax hk
  rw [hb] at hp
  have hle : w ≤ ((min 200 (300-(100*k+s)) : ℕ):ℝ) := by
    rw [Nat.cast_min, Nat.cast_sub hk]
    push_cast at h2 ⊢
    exact le_min h1 (by linarith)
  exact pieces_at hp hc (by exact_mod_cast h0) hle hd ht

end Reservations.Exterior.CertKernel.Ultra
