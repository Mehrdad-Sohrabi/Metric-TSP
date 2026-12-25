import Reservations.TransferUnmarked

/-!
# Routing the shared events through the actual owner types

No paid event is left at a double owner or a paired child. Moving
those shares does not change the allocation of a strict event.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 1500000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family}

structure Allocation (Z : D.Family) where
  S : D.DrawShares
  later : ∀ j k i b, D.mark j = D.mark k + D.value i b → level D j < level D k →
    ∀ x s, S.σ j k i b x s = 0
  clear : ∀ j, number (Z j).code ≠ 0 → number (Z j).code ≠ 100 →
    ∀ x s, requirementD S j x s = 0

namespace Allocation
variable (u : Allocation Z)

theorem has_single {j : J} {x : Mask A} {s : J → Bool} (e : D.SingleEvent x s j) :
    1/2 ≤ requirementD u.S j x s := by
  unfold requirementD
  apply le_max_of_le_left
  simp [ind,e]

theorem has_triple {j : J} {x : Mask A} {s : J → Bool} (e : D.TripleEvent x s j) :
    1 ≤ requirementD u.S j x s :=
  le_max_of_le_right (le_max_of_le_left (one_le_ind e))

theorem has_pair {j k i : J} {b : Bool} {x : Mask A} {s : J → Bool}
    (e : D.PairEventAt x s j k i b) :
    u.S.σ j k i b x s ≤ requirementD u.S j x s :=
  le_max_of_le_right (le_max_of_le_right (le_pairShareD _ e))

theorem higher {j k i : J} {b : Bool} {x : Mask A} {s : J → Bool}
    (e : D.PairEventAt x s j k i b) (lt : level D k < level D j) :
    u.S.σ j k i b x s = 1 := by
  have rev : D.mark k = D.mark j + D.value i b := (cancel_right e.2.2.1).symm
  have h := u.S.cover x s j k i b e
  rw [u.later k j i b rev lt,add_zero] at h
  exact (u.S.le_one j k i b x s).antisymm h

end Allocation
end Reservations.Selection.System.Transfer

namespace Reservations.Cover.CycleTree.Order
open Finset TSPGap Parity Selection.System Selection.System.Transfer
open scoped Classical
set_option maxHeartbeats 1850000
variable {V I J : Type} [Fintype J] {B : Basis V I J} {s : Option I → V → F}
    {idx : J → ℕ} (o : CycleTree.Order B s idx) [Fintype (Owners B s)]

def route (law : o.ChildLaw) (reg : o.system.Regular) (hh : o.system.Distinct)
    (Z : o.system.Family) (z : Split o.system) : Allocation Z where
  S := (o.dropTwoD law reg hh (z.draw reg hh)).dropDouble reg hh
  later := by
    intro j k i b eq lt x t
    have rev : o.system.mark k = o.system.mark j + o.system.value i b :=
      (Transfer.cancel_right eq).symm
    have top : o.system.Top (Transfer.level o.system j) (o.system.mark j) :=
      o.system.height_top reg (hh.nz j)
    have nd : ¬o.system.Double k := by
      intro dk
      obtain ⟨P⟩ := o.system.doubled hh dk
      have a := double_pair_le_top hh P rev top
      have d := strict_top reg hh rev lt
      omega
    have nt : ¬o.TwoOwner k := by
      intro tk
      obtain ⟨q⟩ := o.pairedSingle tk.1 tk.2
      have hk : Transfer.level o.system k = o.system.ht q.k :=
        o.system.unique_top (o.system.height_top reg (hh.nz k))
          (o.system.repr_top q.c q.b q.earlier (q.pair.trans (add_comm _ _)))
      exact o.no_strict_paired law hh q tk.1 rev top (lt.trans_eq hk)
    rw [DrawShares.dropDouble_σ,dropTwoD_σ]
    simp [nd,nt,Split.draw,Split.amount,lt,lt.asymm]
  clear := by
    intro j h0 h1 x t
    cases hz : Z j with
    | empty no => exact (h0 (hz.symm ▸ code_empty no)).elim
    | double P => exact requirementD_dropDouble_double reg hh _ P x t
    | single q =>
      by_cases hp : o.system.pairedChild j
      · rw [o.requirementD_paired law reg hh _ q hp x t]
        exact o.pairShareD_two law reg hh _ ⟨hp,q.single⟩ x t
      exact (h1 (by rw [hz,code_single q hp])).elim
end Reservations.Cover.CycleTree.Order
#print axioms Reservations.Cover.CycleTree.Order.route
