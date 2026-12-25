import Reservations.DonorOverlap
import Reservations.LayoutPlan
import Reservations.Topup
/-!
# The seven common state bits at a represented incidence (§13)

The two descriptions swap their two lower rows, swap their two lower
mark bits and orientations, and complement the upper orientation. The
joint event is counted using the actual distribution on all masks and
signs. Only the two separate one-sided counts have to be estimated.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.SharedBits
open Finset Parity Classical DonorTickets
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

def pack (a b c d p u v : Bool) :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*p.toNat + 32*u.toNat + 64*v.toNat

theorem swap_pack : ∀ a b c d p u v,
    swap (pack a b c d p u v) = pack b a d c (!p) v u := by decide +kernel

theorem range_pack : ∀ a b c d p u v, pack a b c d p u v < 128 := by decide +kernel

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k : J} (p : D.SinglePair j) (q : D.SinglePair k)

def code (x : Mask A) (s : J → Bool) :=
  pack (decide (x (D.value p.i p.b) ≠ 0)) (decide (x (D.value q.i q.b) ≠ 0))
    (decide (x (D.mark p.i) ≠ 0)) (decide (x (D.mark q.i) ≠ 0))
    (decide (s p.k = p.c)) (decide (s p.i = p.b)) (decide (s q.i = q.b))

theorem reverse_code (hk : p.k = q.k) (hc : p.c = !q.c)
    (x : Mask A) (s : J → Bool) : code q p x s = swap (code p q x s) := by
  rw [code,code,swap_pack,hk,hc]
  congr 1
  cases s q.k <;> cases q.c <;> rfl

abbrev Event (J A : Type) [AddCommGroup A] [Module F A] :=
  Mask A → (J → Bool) → Prop

def ticks (D : System I J A) (E : Event J A) : ℝ :=
  32768 * D.mean (fun x s => ind (E x s))

def bin (E : Event J A) (t : ℕ) := ticks D (fun x s => E x s ∧ code p q x s = t)

theorem ticks_mono {E F : Event J A} (h : ∀ x s, E x s → F x s) :
    ticks D E ≤ ticks D F := by
  unfold ticks
  exact mul_le_mul_of_nonneg_left (D.mean_mono (fun x s => ind_imp (h x s))) (by norm_num)

theorem partition (E : Event J A) :
    ticks D E = ∑ t ∈ range 128, bin p q E t := by
  have ident (x : Mask A) (s : J → Bool) :
      ind (E x s) = ∑ t ∈ range 128, ind (E x s ∧ code p q x s = t) := by
    have mem : code p q x s ∈ range 128 := mem_range.mpr (range_pack ..)
    rw [sum_eq_single_of_mem _ mem]
    · simp
    · intro i _ hi
      simp [ind,Ne.symm hi]
  unfold bin ticks
  rw [← mul_sum, ← D.mean_sum _ (fun t x s => ind (E x s ∧ code p q x s = t))]
  exact congrArg (fun g => 32768 * D.mean g) (funext fun x => funext fun s => ident x s)

/-- A one-sided test may be any superset of the joint event.
The bound on totals is needed only when no two-sided histogram is used. -/
def SplitTest (p : D.SinglePair j) (q : D.SinglePair k)
    (P : Port) (E : Event J A) :=
  ∀ t < 128, bin p q E t ≤ cell P.profile.counts t

theorem coupled_of_split {P Q : Port} {E L R : Event J A}
    (hk : p.k = q.k) (hc : p.c = !q.c)
    (left : ∀ x s, E x s → L x s) (right : ∀ x s, E x s → R x s)
    (test :
      if P.profile.counts.isEmpty || Q.profile.counts.isEmpty then
        ticks D L ≤ P.total ∧ ticks D R ≤ Q.total
      else SplitTest p q P L ∧ SplitTest q p Q R) :
    Coupled P Q (ticks D E) := by
  unfold Coupled
  split
  next h =>
    rw [ite_eq_left h] at test
    exact ⟨(ticks_mono left).trans test.1,(ticks_mono right).trans test.2⟩
  next h =>
    rw [ite_eq_right h] at test
    refine ⟨bin p q E,(partition p q E).le,?_,?_⟩
    · intro t ht
      apply le_trans _ (test.1 t ht)
      exact ticks_mono fun x s u => ⟨left x s u.1,u.2⟩
    intro t ht
    have small : ∀ i ∈ range 128, swap i < 128 := by decide +kernel
    apply le_trans _ (test.2 _ (small t (mem_range.mpr ht)))
    apply ticks_mono
    exact fun x s u => ⟨right x s u.1,(reverse_code p q hk hc x s).trans (congrArg swap u.2)⟩

end Reservations.Selection.System.Transfer.SharedBits
#print axioms Reservations.Selection.System.Transfer.SharedBits.coupled_of_split
