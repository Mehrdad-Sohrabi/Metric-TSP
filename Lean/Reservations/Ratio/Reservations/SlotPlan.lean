import Reservations.EntryMean

/-!
# Building a real plan from a simultaneous assignment of slot errors

State A and the unmarked rows follow the signs of their original
coefficients. At an active mark the designated slot is positive.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1200000

variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def invoice (u : I → ℝ) (f : Payments J A) : Plan J A :=
  fun x s => ⟨D.preferred x s,D.byRow (fun j b => f j b x s)
    (fun a => if x a = 0 ∧ D.positiveOrd u a then 13/12 else 3/2)⟩

structure Size (f : Payments J A) : Prop where
  range : ∀ j b x s, -1/6 ≤ f j b x s ∧ f j b x s ≤ 3/2
  retained : ∀ j b (x : Mask A) s, x (D.mark j) ≠ 0 → 2/3 ≤ f j b x s
  absent : ∀ j b (x : Mask A) s, x (D.mark j) ≠ 0 → x (D.value j b) ≠ 0 → f j b x s = 3/2

def FourSlots (f : Payments J A) :=
  ∀ (x : Mask A) (s : J → Bool) j i k b c, x (D.mark j) = 0 →
    D.ht k < D.ht i → D.mark j = D.value i b + D.value k c →
    D.preferred x s (D.value i b) = D.preferred x s (D.value k c) →
    1 ≤ f j true x s + f j false x s + f i b x s + f k c x s

def FourMixed (f : Payments J A) :=
  ∀ (x : Mask A) (s : J → Bool) j i b a, x (D.mark j) = 0 →
    D.Ordinary a → ¬ D.slotRow a → D.mark j = D.value i b+a →
    x (D.mark i) = 0 → x (D.value i b) = 0 → s i = b →
    -1/12 ≤ f j true x s + f j false x s + f i b x s

def FiveSlots (f : Payments J A) :=
  ∀ (x : Mask A) (s : J → Bool) j i k l b c e, x (D.mark j) = 0 →
    D.value i b ≠ D.value k c → D.value i b ≠ D.value l e → D.value k c ≠ D.value l e →
    D.mark j = D.value i b+(D.value k c+D.value l e) →
    x (D.mark i) = 0 → x (D.mark k) = 0 → x (D.mark l) = 0 →
    Even (pop (decide (s i = b))+pop (decide (s k = c))+pop (decide (s l = e))) →
    0 ≤ f j true x s + f j false x s + f i b x s + f k c x s + f l e x s

variable {u : I → ℝ} {f : Payments J A} {x : Mask A} {s : J → Bool}

theorem invoice_slot (hh : D.Distinct) (j : J) (b : Bool) :
    (D.invoice u f x s).err (D.value j b) = f j b x s := by simp only [invoice,D.by_slot hh]

theorem invoice_pair (hh : D.Distinct) (j : J) :
    (D.invoice u f x s).pairSum D j = f j true x s + f j false x s := by
  rw [Panel.pairSum,D.invoice_slot hh,D.invoice_slot hh]

theorem invoice_other {a : A} (h : ¬D.slotRow a) :
    (D.invoice u f x s).err a = if x a = 0 ∧ D.positiveOrd u a then 13/12 else 3/2 :=
  by simp only [invoice,D.by_other _ _ h]

theorem invoice_range (hf : D.Size f) (a : A) :
    -1/6 ≤ (D.invoice u f x s).err a ∧ (D.invoice u f x s).err a ≤ 3/2 := by
  simp only [invoice,byRow]
  split
  · exact hf.range _ _ _ _
  try dsimp only
  split <;> norm_num

theorem invoice_active (hh : D.Distinct) (hf : D.Size f) {j : J}
    (hp : (D.invoice u f x s).single (D.value j true))
    (hv : (D.invoice u f x s).single (D.value j false)) : x (D.mark j) = 0 := by
  by_contra hm
  have eq (b : Bool) (hb : (D.invoice u f x s).single (D.value j b)) : x (D.value j b) = 0 := by
    by_contra hn
    rw [Panel.single,D.invoice_slot hh,hf.absent j b x s hm hn] at hb
    exact lt_irrefl _ hb
  exact hm (by rw [← D.partner j true,map_add,eq true hp,Bool.not_true,eq false hv,zero_add])

theorem invoice_mixed (hh : D.Distinct) (hf : D.Size f) (hm : D.FourMixed f)
    {j i : J} {b : Bool} {a : A} (act : x (D.mark j) = 0)
    (ha : D.Ordinary a) (ns : ¬D.slotRow a) (eq : D.mark j = D.value i b + a)
    (hs : D.preferred x s (D.value i b) = D.preferred x s a)
    (live : (D.invoice u f x s).single a) :
    1 ≤ (D.invoice u f x s).pairSum D j + (D.invoice u f x s).err (D.value i b) +
      (D.invoice u f x s).err a := by
  rw [D.invoice_pair hh,D.invoice_slot hh,D.invoice_other ns]
  rw [Panel.single,D.invoice_other ns] at live
  split at live
  swap
  · exact (lt_irrefl _ live).elim
  rename_i hp
  rw [ite_eq_left hp]
  by_cases hi : x (D.mark i) = 0
  · rw [D.prefer_not_slot x s ns] at hs
    have hb := ((D.prefer_slot hh x s i b).mp hs).resolve_left (not_not.mpr hi)
    have hz : x (D.value i b) = 0 := by simpa [eq,hp.1] using act
    linarith only [hm x s j i b a act ha ns eq hi hz hb]
  · linarith only [hf.retained i b x s hi,(hf.range j false x s).1,
      (hf.range j true x s).1]

end Reservations.Selection.System
#print axioms Reservations.Selection.System.invoice_mixed
