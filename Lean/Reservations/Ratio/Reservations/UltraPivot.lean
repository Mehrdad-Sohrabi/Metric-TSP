import Reservations.UltraStride

/-! ## Soundness of one unrolled pivot -/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset CopoSquare
set_option maxHeartbeats 1500000
set_option maxRecDepth 2600
set_option exponentiation.threshold 300

theorem pivotBody_pass {p a x row col shift : ℕ} {cap : Bool} {more : ℕ → ℕ → Bool}
    (pass : pivotBody p a x row col shift cap more = true) :
    x ≤ p ∧ ((row=0 ∧ more p a = true) ∨
      (cap = true ∧ more p (advance a (row <<< shift) col (p-x)) = true)) := by
  unfold pivotBody at pass
  split at pass
  · contradiction
  · rename_i hx
    refine ⟨Nat.ble_eq.mp hx,?_⟩
    split at pass
    · rename_i he
      exact Or.inl ⟨Nat.beq_eq.mp he,pass⟩
    · have h := Bool.and_eq_true_iff.mp pass
      exact Or.inr ⟨(Bool.and_eq_true_iff.mp h.1).2,h.2⟩

def Caps (t p a : ℕ) (cap : Bool) :=
  cap = true → ∀ i, i < 8 → packedLoss t p a i * packedLoss t p a i ≤
    p * (p - extract a (272*(8*t+t)))

def Proves (t n : ℕ) (checker : ℕ → ℕ → Bool) :=
  ∀ {p : ℕ} {X : Grid}, p ≤ tiny → Within t X → Sym X →
    checker p (tab X) = true → Copos (form X p t n)

theorem prove_step {t n : ℕ} {checker more : ℕ → ℕ → Bool}
    {cap : ℕ → ℕ → Bool} (ht : t+n=7)
    (eq : ∀ p a, checker p a = stepTest t n p a (cap p a) more)
    (hc : ∀ p a, Caps t p a (cap p a))
    (hm : Proves (t+1) n more) : Proves t (n+1) checker := by
  intro p X hp hx hs pass
  rw [eq] at pass
  have hb := within_band (show t < 8 by omega) hx
  have e := pivotBody_pass pass
  rw [extract_tab hb (by omega) (by omega)] at e
  have hL (i) (hi : i < 8) := packedLoss_eq (p:=p) (t:=t) (i:=i) (by omega) hi hb
  let L := packedLoss t p (tab X)
  obtain ⟨hd,⟨hr, hn⟩|⟨hr, hn⟩⟩ := e
  · have hz := stride_zero ht hr
    have le (i) (hi : i < 8) : loss t p X i = 0 := (hL i hi).symm.trans (hz i hi)
    have cap' : Cap t p X := by
      intro i hi
      rw [le i hi,zero_mul];exact Nat.zero_le _
    apply step_sound ht hs hd cap'
    apply hm hp (within_change hp hx cap') (sym_change hs)
    have he : tab (changeGrid t p X) = tab X := by
      apply tab_congr
      intro i j hi hj
      rw [changeGrid,le i hi,le j hj,bump,mul_zero,mul_zero,add_zero,
        Nat.div_eq_of_lt (by decide : mask < band),add_zero]
    rw [he];exact hn
  · have cap' : Cap t p X := by
      intro i hi
      have a := hc p (tab X) hr i hi
      rw [hL i hi,extract_tab hb (by omega) (by omega)] at a
      exact a
    apply step_sound ht hs hd cap'
    apply hm hp (within_change hp hx cap') (sym_change hs)
    have he := outer_stride (L:=L) ht (fun _ hi => packedLoss_low hi)
    have he' : tab (fun i j => L i * L j) =
        tab (fun i j => loss t p X i * loss t p X j) := by
      exact tab_congr fun i j hi hj => congrArg₂ (·*·) (hL i hi) (hL j hj)
    have H := advance_eq (X:=X) (L:=loss t p X) hp
      (show delta t p X ≤ p from Nat.sub_le ..) cap' (he.trans he')
    change more p (tab (fun i j => X i j + bump (delta t p X) (loss t p X i) (loss t p X j))) = true
    rw [←H];exact hn

theorem last_sound : Proves 7 1 pivot7 := by
  intro p X _ hx hs pass
  have hb := within_band (by decide : 7 < 8) hx
  have hd : extract (tab X) (272*(8*7+7)) ≤ p := Nat.ble_eq.mp pass
  rw [extract_tab hb (by decide) (by decide)] at hd
  have hc : Cap 7 p X := by
    intro i hi
    simp [loss,show ¬7 < i by omega]
  apply step_sound (n:=0) (by decide) hs hd hc
  intro z _
  simp [qform]
end Reservations.Exterior.CertKernel.Ultra
