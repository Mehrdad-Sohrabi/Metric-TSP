import Reservations.TransferLower

/-!
# The two uncontested pivots of a lower source estimate

State-dependent demands at the lower donor may read a future
neighboring bit. Neither the owner's own pivot nor the upper
donor's pivot can be that neighbor. The only possible conflict
is the mark pivot, which is treated separately.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {w : OwnerPlan Z} {i j : J}
    {f : Draw J A}

theorem split_stage (b C V : Bool) (h : Balanced D j f) :
    D.mean (fun x s => ind (decide (x (D.value j b) = 0) = C) *
      (ind (decide (s j = b) = V) * f x s)) = D.mean f / 4 := by
  let g : Draw J A := fun x s => ind (decide (s j = b) = V) * f x s
  have a : (fun x s => g x s + g x (flip j s)) = f := by
    funext x s
    simp only [g,h.2 x s]
    cases b <;> cases V <;> cases u : s j <;> simp [ind,flip,u]
  have m := congrArg D.mean a
  rw [D.mean_add,D.mean_flip] at m
  obtain ⟨δ,z⟩ := shift_exists D (D.ht j) (D.bound j)
  have fixed : ∀ x s, g (x+δ) s = g x s := fun x s => by simp only [g,h.1 z x s]
  rw [z.half (D.top j b) C fixed]
  linarith only [m]

theorem stable_balance (h : Stable D i f) (lt : D.ht i < D.ht j)
    (ne : level D j ≠ level D i) : Balanced D j f :=
  ⟨fun {_} z x s => h (History.high z lt ne x s),fun x s => h (History.coin lt x s)⟩

theorem Balanced.mul {g : Draw J A} (a : Balanced D i f) (b : Balanced D i g) :
    Balanced D i (fun x s => f x s * g x s) :=
  ⟨fun {_} z x s => congrArg₂ (· * ·) (a.1 z x s) (b.1 z x s),
    fun x s => congrArg₂ (· * ·) (a.2 x s) (b.2 x s)⟩

theorem owner_invariant (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
    (lt : D.ht q.i < level D q.k) (stable : Stable D q.i f)
    (b C z : Bool) :
    D.mean (fun x s => (if z then ownerPart q b C else ownerPartB q b C) x s * f x s) =
      D.mean (fun x s => miss (D.mark q.k) x * f x s) / 16 := by
  have low : level D q.i < D.ht q.i :=
    D.lower_top (D.height_top reg (hh.nz q.i)) (D.mark_lower q.i)
  have own : level D j = D.ht q.k :=
    D.unique_top (D.height_top reg (hh.nz j))
      (D.repr_top q.c q.b q.earlier (q.pair.trans (add_comm _ _)))
  let m : Draw J A := fun x _ => miss (D.mark q.k) x
  let B : Draw J A := fun x s => ind (decide (x (D.value q.k q.c) = 0) = z) *
    (ind (decide (s q.k = q.c) = false) * (m x s * f x s))
  have bal : Balanced D q.k (fun x s => m x s * f x s) := by
    have em : D.Readable (D.ht q.k) m :=
      (readable_markZero (D:=D) (i:=q.k) le_rfl).comp ind
    exact (balanced_of_early (early_of_readable em)).mul
      (stable_balance stable q.earlier (low.trans lt).ne.symm)
  have mb : D.mean B = D.mean (fun x s => m x s * f x s) / 4 :=
    split_stage q.c z false bal
  have hb : Balanced D j B := by
    have ha : D.Readable (D.ht j) (fun x (_ : J → Bool) =>
        ind (decide (x (D.value q.k q.c) = 0) = z)) :=
      ((readable_value (D:=D) q.k q.c).mono q.below).comp (fun val => ind (decide (val = 0) = z))
    have hc : D.Readable (D.ht j) (fun (_ : Mask A) (s : J → Bool) =>
        ind (decide (s q.k = q.c) = false)) :=
      (Readable.coin q.below).comp (fun val => ind (decide (val = q.c) = false))
    have hm : D.Readable (D.ht j) m :=
      (readable_markZero (D:=D) (i:=q.k) q.below.le).comp ind
    exact (balanced_of_early (early_of_readable ha)).mul
      ((balanced_of_early (early_of_readable hc)).mul
      ((balanced_of_early (early_of_readable hm)).mul
      (stable_balance stable (q.earlier.trans q.below)
        (fun eq => (low.trans q.earlier).ne (eq.symm.trans own)))))
  have eq : (fun x s => (if z then ownerPart q b C else ownerPartB q b C) x s * f x s) =
      fun x s => ind (decide (x (D.value j b) = 0) = C) *
        (ind (decide (s j = b) = (if z then !C else false)) * B x s) := by
    funext x s
    have nz : x (D.value q.k q.c) = 1 ↔ x (D.value q.k q.c) ≠ 0 := by
      rcases binary (x (D.value q.k q.c)) with h|h <;> simp [h]
    cases z <;> simp only [Bool.false_eq_true,ite_false,ite_true,ownerPart,ownerPartB,
      symbol_three,symbol_five,nz,B,m,miss,ind_and,decide_eq_false_iff_not,decide_eq_true_eq] <;> ring
  rw [eq,split_stage b C _ hb,mb]
  unfold m
  ring

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.owner_invariant
