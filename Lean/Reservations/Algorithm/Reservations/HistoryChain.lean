import Reservations.HistoryLaw
import Reservations.LayoutPlan

/-!
# Matching consecutive doubles to the unused slots

The order stored in a double panel selects exactly one of the two
representations at a double parent. The other lower slot supplies the
first history symbol. Repeating the operation supplies the second.
-/
noncomputable section
namespace Reservations.Selection.System.Doubled
open Finset Parity LocalBits
open scoped Classical
set_option maxHeartbeats 1000000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} (p : D.Doubled j) (q : D.Doubled p.i)

/-- The lower slot at the discarded parent representation. -/
def unused (p : D.Doubled j) (q : D.Doubled p.i) : J × Bool :=
  if p.b = q.d then (q.l,q.c) else (q.k,q.b)

theorem align (hh : D.Distinct) :
    p.k = q.i ∧
      ((p.b = q.d ∧ p.l = q.k ∧ p.c = q.b) ∨
       (p.b = !q.d ∧ p.l = q.l ∧ p.c = q.c)) := by
  have lt : D.ht p.l < D.ht p.k := by simpa [q.double] using p.order
  have high := D.inj (D.unique_top (D.repr_top _ _ lt p.parent)
    (D.repr_top _ _ q.lt q.left))
  refine ⟨high,?_⟩
  by_cases h : p.b = q.d
  · left
    have hpair := p.parent
    rw [high,h] at hpair
    exact ⟨h,D.slot_unique hh (add_left_cancel (hpair.symm.trans q.left))⟩
  · right
    have h' : p.b = !q.d := by cases h1 : p.b <;> cases h2 : q.d <;> simp_all
    have hpair := p.parent
    rw [high,h'] at hpair
    exact ⟨h',D.slot_unique hh (add_left_cancel (hpair.symm.trans q.right))⟩

theorem push_history (hh : D.Distinct) {R : Type} [Fintype R] {past : R → J}
    (tr : D.Track q.k q.l q.b q.c past) :
    D.Track p.k p.l p.b p.c (adjoin (p.unused q).1 past) := by
  obtain ⟨hi,hs⟩ := p.align q hh
  rcases hs with ⟨hb,hl,hc⟩|⟨hb,hl,hc⟩
  · unfold unused
    rw [hi,hb,hl,hc,ite_eq_left rfl]
    exact tr.extend q.lt q.lt' q.parent q.d
  · have hn : p.b ≠ q.d := by rw [hb]; simp
    unfold unused
    rw [ite_eq_right hn,hi,hb,hl,hc]
    exact tr.swap.extend q.lt' q.lt (q.parent.trans (add_comm _ _)) (!q.d)

theorem one_history (hh : D.Distinct) :
    D.Track p.k p.l p.b p.c (adjoin (p.unused q).1 (fun e : Empty => e.elim)) :=
  p.push_history q hh (D.base_track hh q.ne _ _)

theorem two_histories (g : D.Doubled q.i) (hh : D.Distinct) :
    D.Track p.k p.l p.b p.c (adjoin (p.unused q).1
      (adjoin (q.unused g).1 (fun e : Empty => e.elim))) :=
  p.push_history q hh (q.one_history g hh)

def symbol (p : D.Doubled j) (q : D.Doubled p.i) (x : Mask A) (s : J → Bool) :=
  history (x (D.mark (p.unused q).1)) (decide (s (p.unused q).1 = (p.unused q).2))

end Reservations.Selection.System.Doubled

namespace Reservations.Selection
open Finset Parity
open scoped Classical
set_option maxHeartbeats 900000

def padding (g : Fin 3 → ℝ) : ℝ := 2*g 0 + g 1 + g 2

def padding2 (g : Fin 3 → Fin 3 → ℝ) : ℝ :=
  padding (fun i => padding (g i))

def boolField : Bool ≃ F where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv a := by cases a <;> decide
  right_inv := by decide

def oneCast (T : Type) : T ≃ (Option Empty → T) where
  toFun t := fun _ => t
  invFun f := f none
  left_inv _ := rfl
  right_inv f := by funext i; rcases i with _|e; rfl; exact e.elim

def twoCast (T : Type) : T × T ≃ (Option (Option Empty) → T) where
  toFun p
    | none => p.1
    | some _ => p.2
  invFun f := (f none,f (some none))
  left_inv _ := rfl
  right_inv f := by funext i; rcases i with _|(_|e); rfl; rfl; exact e.elim

namespace System
theorem tally_equiv {R U X Y : Type} [Fintype R] [Fintype U] [Fintype X] [Fintype Y]
    (g : (R → F) → (U → Bool) → ℝ) (b : X ≃ (R → F)) (c : Y ≃ (U → Bool)) :
    tally g = ∑ x,∑ y,g (b x) (c y) := by
  unfold tally
  rw [← Equiv.sum_comp b]
  exact sum_congr rfl (fun x _ => (Equiv.sum_comp c _).symm)

theorem padding_count (g : Fin 3 → ℝ) :
    tally (fun h t => g (history (h (none : Option Empty)) (t (none : Option Empty)))) =
      padding g := by
  rw [tally_equiv _ (boolField.trans (oneCast F)) (oneCast Bool)]
  simp [padding,oneCast,boolField,history]
  ring

theorem padding_count2 (g : Fin 3 → Fin 3 → ℝ) :
    tally (fun (h : Option (Option Empty) → F) (t : Option (Option Empty) → Bool) =>
      g (history (h none) (t none)) (history (h (some none)) (t (some none)))) =
      padding2 g := by
  rw [tally_equiv _ ((Equiv.prodCongr boolField boolField).trans (twoCast F)) (twoCast Bool)]
  simp [Fintype.sum_prod_type,padding,padding2,twoCast,boolField,history]
  ring

end System
end Reservations.Selection
#print axioms Reservations.Selection.System.Doubled.two_histories
#print axioms Reservations.Selection.System.padding_count2

namespace Reservations.Selection.System.Doubled
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1100000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} (p : D.Doubled j) (q : D.Doubled p.i)

/-- When both symbols come from actual unused slots, their joint law
conditional on the child's panel is the product of the two padding laws. -/
theorem two_symbol_mean (r : D.Doubled q.i) (reg : D.Regular) (hh : D.Distinct)
    (g : Readout → Fin 3 → Fin 3 → ℝ) :
    D.mean (fun x s => g ((Profile.double p).read x s) (p.symbol q x s) (q.symbol r x s)) =
    tally (fun w t => padding2 (g (doubleRead w t)))/16384 := by
  let sign := adjoin (p.unused q).2 (adjoin (q.unused r).2 (fun e : Empty => e.elim))
  have h := D.history_law reg (p.two_histories q r hh) p.lt p.lt' p.top p.zero p.d sign
    p.parent p.left (fun a z => g a (z none) (z (some none)))
  have rem (a : Readout) := padding_count2 (g a)
  simp only [rem,Fintype.card_option,Fintype.card_empty] at h
  norm_num at h
  exact h

/-- When only the first symbol is visible at a real unused slot, average
over padding in the second argument. The result has the same denominator. -/
theorem one_symbol_mean (reg : D.Regular) (hh : D.Distinct)
    (g : Readout → Fin 3 → Fin 3 → ℝ) :
    D.mean (fun x s => padding (g ((Profile.double p).read x s) (p.symbol q x s))/4) =
    tally (fun w t => padding2 (g (doubleRead w t)))/16384 := by
  let sign := adjoin (p.unused q).2 (fun e : Empty => e.elim)
  have h := D.history_law reg (p.one_history q hh) p.lt p.lt' p.top p.zero p.d sign
    p.parent p.left (fun a z => padding (g a (z none)))
  have rem (a : Readout) := padding_count (fun i => padding (g a i))
  simp only [rem,Fintype.card_option,Fintype.card_empty] at h
  norm_num at h
  have eq (f : Draw J A) : D.mean (fun x s => f x s / 4) = D.mean f / 4 := by
    simp only [div_eq_mul_inv,mul_comm _ ((4:ℝ)⁻¹),D.mean_mul]
  rw [eq]
  change D.mean (fun x s => padding (g ((Profile.double p).read x s) (p.symbol q x s))) =
    tally (fun w t => padding2 (g (doubleRead w t)))/4096 at h
  rw [h]
  ring

end Reservations.Selection.System.Doubled
#print axioms Reservations.Selection.System.Doubled.two_symbol_mean
#print axioms Reservations.Selection.System.Doubled.one_symbol_mean
