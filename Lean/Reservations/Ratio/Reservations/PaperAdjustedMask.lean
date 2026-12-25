import Reservations.PaperAdjustedCells

/-!
# Conditional sign bounds for the adjusted reward

The mask and the owner's state and sign are fixed throughout.
Only the independent two or three signs in the donor's own panel
are averaged. This yields a uniform upper bound of one half.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 2700000

def smallRead (L : Layout) (d : F) (t : Bool) (k : ℕ) :=
  smallCell L (((entries L (if d=1 then 1 else 2) t).find? (fun z => z.key == k)).getD
    ⟨k,0,0,[]⟩) t

theorem small_read (L : Layout) (d : F) (t : Bool) (k : ℕ) :
    smallPay L ⟨d,0,t,k⟩ = (smallRead L d t k : ℝ) / 50000000000 := by
  let u : Data := (d,0,t)
  have eq : lookup (Reservations.Selection.table L u) k =
      ((Reservations.Selection.table L u).find? (fun z => z.key == k)).getD ⟨k,0,0,[]⟩ := by
    cases h : (Reservations.Selection.table L u).find? (fun z => z.key == k) with
    | none =>
      have miss : ¬ ∃ c ∈ Reservations.Selection.table L u, c.key = k := by
        rintro ⟨c,hc,e⟩
        exact List.find?_eq_none.mp h c hc (by simp [e])
      rw [lookup,dite_eq_right miss]
      rfl
    | some c =>
      have e : c.key = k := eq_of_beq (List.find?_some (p:=fun z : Cell => z.key == k) h)
      have h₁ := lookup_mem (actual_checked L) u (List.mem_of_find?_eq_some h)
      rw [e] at h₁
      exact h₁
  have rt : rightBit u = t := by simp [rightBit,u]
  have st : state u = (if d = 1 then 1 else 2) := by simp [state,u]
  change (smallCell _ (lookup (Reservations.Selection.table L u) k) (rightBit u) : ℝ) / _ = _
  rw [eq,Reservations.Selection.table,rt,st]
  rfl

def sumTwo (f : Bool → Bool → Int) (a b : Bool) :=
  f a b + f (!a) b + f a (!b) + f (!a) (!b)
def sumThree (f : Bool → Bool → Bool → Int) (a b c : Bool) :=
  sumTwo (f a) b c + sumTwo (f (!a)) b c

theorem sumTwo_all (f : Bool → Bool → Int) (a b : Bool) :
    sumTwo f a b = sumTwo f false false := by
  cases a <;> cases b <;> simp only [sumTwo,Bool.not_true,Bool.not_false] <;> omega

theorem sumThree_all (f : Bool → Bool → Bool → Int) (a b c : Bool) :
    sumThree f a b c = sumThree f false false false := by
  unfold sumThree
  rw [sumTwo_all _ b c,sumTwo_all _ b c]
  cases a <;> simp only [Bool.not_true,Bool.not_false] <;> omega

def keyThree (u v h k : F) (a b c : Bool) :=
  1000 * digit u (u+v) a + 100 * digit u h b + 10 * digit v (u+v) (!a) + digit v k c

theorem small_two_bound (L : Layout) (d : F)
    (ok : L = .l100 ∨ L = .l200 ∧ d = 1) :
    ∀ (u h k : F) (t : Bool),
      sumTwo (fun a b => smallRead L d t (two_key u h k a b)) false false ≤ 100000000000 := by
  rcases ok with rfl|⟨rfl,rfl⟩
  · revert d
    decide +kernel
  decide +kernel

theorem small_three_bound (L : Layout) (hL : 300 ≤ number L) :
    ∀ (u v h k : F) (t : Bool),
      sumThree (fun a b c => smallRead L 1 t (keyThree u v h k a b c)) false false false ≤
        200000000000 := by
  cases L <;> first | exact (absurd hL (by decide)) | decide +kernel

theorem small_two (L : Layout) (d : F) (ok : L = .l100 ∨ L = .l200 ∧ d = 1)
    (u h k : F) (t a b : Bool) :
    let f := fun y z => smallPay L ⟨d,0,t,two_key u h k y z⟩
    f a b + f (!a) b + f a (!b) + f (!a) (!b) ≤ 2 := by
  dsimp only
  simp only [small_read,←add_div]
  rw [div_le_iff₀ (by norm_num),show (2:ℝ)*50000000000 = 100000000000 by norm_num]
  have e := (sumTwo_all (fun a b => smallRead L d t (two_key u h k a b)) a b).le.trans
    (small_two_bound L d ok u h k t)
  unfold sumTwo at e
  exact_mod_cast e

theorem small_three (L : Layout) (hL : 300 ≤ number L)
    (u v h k : F) (t a b c : Bool) :
    let f := fun y z w => smallPay L ⟨1,0,t,keyThree u v h k y z w⟩
    (f a b c + f a (!b) c + f a b (!c) + f a (!b) (!c)) +
    (f (!a) b c + f (!a) (!b) c + f (!a) b (!c) + f (!a) (!b) (!c)) ≤ 4 := by
  dsimp only
  simp only [small_read,←add_div]
  rw [div_le_iff₀ (by norm_num),show (4:ℝ)*50000000000 = 200000000000 by norm_num]
  have e := (sumThree_all (fun a b c => smallRead L 1 t (keyThree u v h k a b c)) a b c).le.trans
    (small_three_bound L hL u v h k t)
  unfold sumThree sumTwo at e
  exact_mod_cast e

end Reservations.Selection.System.Transfer
