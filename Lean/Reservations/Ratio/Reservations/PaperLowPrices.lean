import Reservations.PaperLowPanel

/-!
# Conditional prices at a lower free panel

After returning to the original denominator 16384 the base
allowances equal 64 and 56. A mask reward of mass r below the pivot
increases these allowances by 1024r and 512r respectively.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}

theorem free_repr (hh : D.Distinct) (Z : D.Family) {i : J} (yes : D.Represented (D.mark i)) :
    Nonempty (FreeRead (Z i)) ∧ number (Z i).code ≠ 0 := by
  cases Z i with
  | empty no => exact (no yes).elim
  | single p => exact ⟨⟨freeSingle hh p⟩,code_single_ne p⟩
  | double p => exact ⟨⟨freeDouble hh p⟩,fun h => by have := code_double p;omega⟩

theorem small_repr (Z : D.Family) {i : J} (one : number (Z i).code = 100) :
    D.Represented (D.mark i) := by
  by_contra no
  have zero := no_code (Z:=Z) no
  omega

namespace LowPanel
variable (S : LowPanel q)

theorem C_price (reg : D.Regular) (hh : D.Distinct) (w : OwnerPlan Z)
    (hpc : ¬D.pairedChild j) (one : number (Z q.i).code = 100)
    (Y : Mask A → ℝ) (nn : ∀ x, 0 ≤ Y x) (read : D.Earlier (D.ht S.k) Y)
    (offer : Offers w q S.k 55 Y)
    {r : ℝ} (mass : r ≤ D.E 0 (fun x => lowMask q 0 x * Y x))
    (price : (w.numbers j).α ≤ 64 + 1024 * r)
    (b C : Bool) : cSide w q b C := by
  have yes := small_repr Z one
  obtain ⟨⟨G⟩,_⟩ := free_repr hh Z yes
  have base := meanC_small reg hh Z q hpc G one S.top S.lk b C
  have step := small_gain w q yes (.inl ⟨rfl,one⟩) S.lk S.ki Y nn offer b C (!C)
  have law := low_stage reg hh q hpc S.top S.lk true Y read b C
  simp only [↓reduceIte] at law
  unfold smallDraw at step
  unfold cSide Totals.takeC
  linarith only [price,mass,law,step,base]

theorem B_price (reg : D.Regular) (hh : D.Distinct) (w : OwnerPlan Z)
    (hpc : ¬D.pairedChild j) (yes : D.Represented (D.mark q.i))
    (Y : Mask A → ℝ) (nn : ∀ x, 0 ≤ Y x) (read : D.Earlier (D.ht S.k) Y)
    (offer : Offers w q S.k 33 Y)
    {r : ℝ} (mass : r ≤ D.E 0 (fun x => lowMask q 1 x * Y x))
    (price : (w.numbers j).β ≤ 56 + 512 * r)
    (b C : Bool) : bSide w q b C := by
  obtain ⟨⟨G⟩,code⟩ := free_repr hh Z yes
  have base := meanB_small reg hh Z q hpc G code S.top S.lk b C
  have step := small_gain w q yes (.inr rfl) S.lk S.ki Y nn offer b C false
  have law := low_stage reg hh q hpc S.top S.lk false Y read b C
  simp only [Bool.false_eq_true,↓reduceIte] at law
  unfold smallDraw at step
  unfold bSide Totals.takeB
  linarith only [price,mass,law,step,base]

def hit (d : F) (x : Mask A) := x (D.value S.t S.e) = d ∧ x (D.mark S.k) = 0

theorem read_hit (d : F) :
    D.Earlier (D.ht S.k) (fun x => ind (S.hit d x)) := by
  intro n hn x
  simp [hit,LinearMap.add_apply,D.mark_lower _ _ hn,(D.top _ _).1 n (S.tk.trans_le hn)]

theorem hit_mass (reg : D.Regular) (hh : D.Distinct) (ne : ¬S.exceptional) (d : F) :
    D.E 0 (fun x => lowMask q d x * ind (S.hit d x)) = 1/16 := by
  have h := fresh_atom_four reg (S.fresh hh ne) d 0 d 0
  simp only [hit,lowMask,miss,ind_and,mul_assoc] at h ⊢
  exact h

theorem U_zero (d : F) {x : Mask A} (hi : x (D.mark q.k) = 0)
    (a : x (D.value q.i q.b) = d) (c : x (D.value S.t S.e) = d) :
    x (D.value S.k S.d) = 0 := by
  rw [S.high,map_add,map_add,c,a,double_zero,add_zero] at hi
  exact hi

end LowPanel
end Reservations.Selection.System.Transfer
