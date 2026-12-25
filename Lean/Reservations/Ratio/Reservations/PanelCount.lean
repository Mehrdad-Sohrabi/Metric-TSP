import Reservations.PanelLaw

/-!
# Exact multiplicities of the panel keys

The hidden orientation of a lower state-A slot can be chosen either way.
An active lower slot fixes its orientation. A double panel uses the two
partner digits at the upper pair, so their orientation is counted once.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed.Table
open scoped Classical
set_option maxHeartbeats 900000

abbrev latent (h : F) (s : Bool) := {t : Bool // h=0 → t=s}

theorem latent_card (a h : F) (s : Bool) :
    Nat.card (latent h s) = Signed.Table.orientations (digit a h s) := by
  unfold latent
  rw [Nat.card_eq_fintype_card]
  exact (by decide : ∀ a h : F, ∀ s : Bool,
    Fintype.card {t : Bool // h=0 → t=s} = Signed.Table.orientations (digit a h s)) a h s

theorem digit_eq : ∀ (a h : F) (s : Bool) (b k : F) (t : Bool),
    digit a h s = digit b k t ↔ a=b ∧ h=k ∧ (h=0 → s=t) := by decide

theorem read_eq {x y : Readout} : x = y ↔ x.own = y.own ∧ x.mark = y.mark ∧
    x.orientation = y.orientation ∧ x.key = y.key := by
  cases x
  cases y
  simp

theorem pair_digit {a h b k u v w z : F} {s t p q : Bool} :
    10 * digit a h s + digit b k t = 10 * digit u v p + digit w z q ↔
      digit a h s = digit u v p ∧ digit b k t = digit w z q := by
  have h1 := digit_range b k t
  have h2 := digit_range w z q
  omega

abbrev SBits := Option (Fin 4) → F
abbrev SCoins := Fin 3 → Bool
abbrev DBits := Option (Option (Fin 4)) → F
abbrev DCoins := Fin 4 → Bool

theorem sread_eq (w v : SBits) (s t : SCoins) :
    singleRead w s = singleRead v t ↔
      w = v ∧ s 0 = t 0 ∧ (w (some 1) = 0 → s 1 = t 1) ∧
      (w (some 3) = 0 → s 2 = t 2) := by
  simp only [read_eq,singleRead,pair_digit,digit_eq]
  constructor
  · rintro ⟨hw,_,h0,⟨a,b,c⟩,d,e,f⟩
    refine ⟨?_,h0,c,f⟩
    funext i
    rcases i with _|i
    · exact hw
    fin_cases i
    · exact a
    · exact b
    · exact d
    · exact e
  · rintro ⟨rfl,h0,h1,h2⟩
    exact ⟨rfl,rfl,h0,⟨rfl,rfl,h1⟩,rfl,rfl,h2⟩

abbrev fiber1 (w : SBits) (s : SCoins) := {z : SBits × SCoins // singleRead z.1 z.2 = singleRead w s}

def singles (w : SBits) (s : SCoins) : fiber1 w s ≃
    latent (w (some 1)) (s 1) × latent (w (some 3)) (s 2) where
  toFun z := by
    obtain ⟨h,_,h1,h2⟩ := (sread_eq _ _ _ _).mp z.property
    rw [h] at h1 h2
    exact (⟨z.val.2 1,h1⟩,⟨z.val.2 2,h2⟩)
  invFun p := ⟨(w,![s 0,p.1.val,p.2.val]),(sread_eq _ _ _ _).mpr
    ⟨rfl,rfl,p.1.property,p.2.property⟩⟩
  left_inv z := by
    obtain ⟨h,hs,_,_⟩ := (sread_eq _ _ _ _).mp z.property
    refine Subtype.ext (Prod.ext h.symm ?_)
    funext i
    fin_cases i
    · exact hs.symm
    · rfl
    · rfl
  right_inv p := by rfl

theorem single_count (L : ℕ) (hl : 0 < L) (ll : L < 300) (w : SBits) (s : SCoins) :
    Nat.card (fiber1 w s) = Signed.Table.multiplicity L (singleRead w s).key := by
  have div (a b : ℕ) (hb : b ≤ 6) : (10*a+b)/10 = a ∧ (10*a+b)%10 = b := by omega
  have hh := div (digit (w (some 0)) (w (some 1)) (s 1)) _
    (digit_range (w (some 2)) (w (some 3)) (s 2)).2
  rw [Nat.card_congr (singles w s),Nat.card_prod]
  simp only [Signed.Table.multiplicity,beq_iff_eq,hl.ne',ite_false,ll,ite_true,singleRead,hh.1,hh.2]
  exact congrArg₂ (· * ·) (latent_card _ _ _) (latent_card _ _ _)

theorem quad_digit (a b c d u v w z : ℕ) (hb : b ≤ 6) (hc : c ≤ 6) (hd : d ≤ 6)
    (hv : v ≤ 6) (hw : w ≤ 6) (hz : z ≤ 6) :
    1000*a+100*b+10*c+d = 1000*u+100*v+10*w+z ↔ a=u ∧ b=v ∧ c=w ∧ d=z := by
  omega

theorem dread_eq (w v : DBits) (s t : DCoins) :
    doubleRead w s = doubleRead v t ↔
      w = v ∧ s 0 = t 0 ∧
      (w (some (some 0)) + w (some (some 2)) = 0 → s 1 = t 1) ∧
      (w (some (some 1)) = 0 → s 2 = t 2) ∧
      (w (some (some 3)) = 0 → s 3 = t 3) := by
  simp only [read_eq,doubleRead]
  rw [quad_digit _ _ _ _ _ _ _ _ (digit_range _ _ _).2 (digit_range _ _ _).2
    (digit_range _ _ _).2 (digit_range _ _ _).2 (digit_range _ _ _).2 (digit_range _ _ _).2]
  simp only [digit_eq]
  constructor
  · rintro ⟨hw,_,h0,⟨hp,_,h1⟩,⟨ha,hma,h2⟩,_,hb,hmb,h3⟩
    refine ⟨?_,h0,h1,h2,h3⟩
    funext i
    rcases i with _|(_|i)
    · exact hw
    · exact hp
    fin_cases i
    · exact ha
    · exact hma
    · exact hb
    · exact hmb
  · rintro ⟨rfl,h0,h1,h2,h3⟩
    exact ⟨rfl,rfl,h0,⟨rfl,rfl,h1⟩,⟨rfl,rfl,h2⟩,
      ⟨rfl,rfl,fun h => congrArg Bool.not (h1 h)⟩,rfl,rfl,h3⟩

abbrev fiber2 (w : DBits) (s : DCoins) :=
  {z : DBits × DCoins // doubleRead z.1 z.2 = doubleRead w s}

def doubles (w : DBits) (s : DCoins) : fiber2 w s ≃
    latent (w (some (some 0))+w (some (some 2))) (s 1) ×
    latent (w (some (some 1))) (s 2) × latent (w (some (some 3))) (s 3) where
  toFun z := by
    obtain ⟨h,_,h1,h2,h3⟩ := (dread_eq _ _ _ _).mp z.property
    rw [h] at h1 h2 h3
    exact (⟨z.val.2 1,h1⟩,⟨z.val.2 2,h2⟩,⟨z.val.2 3,h3⟩)
  invFun p := ⟨(w,![s 0,p.1.val,p.2.1.val,p.2.2.val]),(dread_eq _ _ _ _).mpr
    ⟨rfl,rfl,p.1.property,p.2.1.property,p.2.2.property⟩⟩
  left_inv z := by
    obtain ⟨h,hs,_,_⟩ := (dread_eq _ _ _ _).mp z.property
    refine Subtype.ext (Prod.ext h.symm ?_)
    funext i
    fin_cases i
    · exact hs.symm
    · rfl
    · rfl
    · rfl
  right_inv p := by rfl

theorem double_count (L : ℕ) (hl : 300 ≤ L) (w : DBits) (s : DCoins) :
    Nat.card (fiber2 w s) = Signed.Table.multiplicity L (doubleRead w s).key := by
  have split (u v t z : ℕ) (hv : v ≤ 6) (ht : t ≤ 6) (hz : z ≤ 6) :
      let k := 1000*u + 100*v + 10*t + z
      k/1000 = u ∧ k/100%10 = v ∧ k%10 = z := by
    dsimp
    omega
  let a := w (some (some 0))
  let b := w (some (some 2))
  let t := w (some none)
  have eq := split (digit t (a+b) (s 1)) _ _ _
    (digit_range a (w (some (some 1))) (s 2)).2 (digit_range (t+(a+b)) (a+b) (!(s 1))).2
    (digit_range b (w (some (some 3))) (s 3)).2
  have h0 : L ≠ 0 := by omega
  rw [Nat.card_congr (doubles w s),Nat.card_prod,Nat.card_prod]
  simp only [Signed.Table.multiplicity,beq_iff_eq,h0,ite_false,hl.not_gt,doubleRead]
  rw [eq.1,eq.2.1,eq.2.2,mul_assoc]
  exact congrArg₂ (· * ·) (latent_card _ _ _)
    (congrArg₂ (· * ·) (latent_card _ _ _) (latent_card _ _ _))

end Reservations.Selection
#print axioms Reservations.Selection.single_count
#print axioms Reservations.Selection.double_count
