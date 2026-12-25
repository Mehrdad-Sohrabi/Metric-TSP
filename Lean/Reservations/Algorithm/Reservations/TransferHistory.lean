import Reservations.TransferShares

/-!
# Access to neighboring endpoint states in the marked allocation

An owner may read the mask and designations through its own pivot.
It may also use a neighboring state at a later pivot, through a fixed
slot of that neighbor. The one-pivot variation bound below is needed
only for type-zero demands. The child estimate needs no variation
term because no child can be such a neighbor of a parental donor.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1550000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {w : OwnerPlan Z} {i j k : J}
    {x y : Mask A} {s t : J → Bool} {l : ℕ}

structure History (D : System I J A) (i : J) (x y : Mask A) (s t : J → Bool) : Prop where
  prior : ∀ {B : Type} {f : Mask A → (J → Bool) → B},
    D.Readable (D.ht i + 1) f → f x s = f y t
  states : ∀ k, level D k = level D i → x (D.value k false) = y (D.value k false)

def Stable (D : System I J A) (i : J) (f : Draw J A) :=
  ∀ {x y s t}, History D i x y s t → f x s = f y t

theorem History.flip (r : History D i x y s t) (k : J) :
    History D i x y (Selection.flip k s) (Selection.flip k t) :=
  ⟨fun {_ _} h => r.prior (h.flipped k),r.states⟩

theorem History.coin (lt : D.ht i < D.ht j) (x : Mask A) (s : J → Bool) :
    History D i x x (Selection.flip j s) s := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro B f read
  apply read.2
  intro k hk
  have ne : k ≠ j := by intro e;subst k;omega
  simp [Selection.flip,ne]

theorem History.shift {δ : Mask A} (z : Shift D l δ) (lt : D.ht i < l)
    (safe : ∀ k, D.ht k = l → level D k ≠ level D i) (x : Mask A) (s : J → Bool) :
    History D i (x+δ) x s s := by
  refine ⟨fun {_ _} h => z.same (h.mono lt) x s,?_⟩
  intro k eq
  have ne : D.ht k ≠ l := fun h => safe k h eq
  rw [LinearMap.add_apply]
  rcases lt_or_gt_of_ne ne with a|a
  · rw [z.low (a:=D.value k false) (fun t ht => (D.top k false).1 t (a.trans_le ht)),add_zero]
  rw [z.fix k a,add_zero]

theorem History.high {δ : Mask A} (z : Shift D (D.ht j) δ) (lt : D.ht i < D.ht j)
    (ne : level D j ≠ level D i) (x : Mask A) (s : J → Bool) :
    History D i (x+δ) x s s :=
  History.shift z lt (fun k h => by rw [D.inj h];exact ne) x s

/-- The 1/16 variation bound corresponds to a loss of at most 1/32
when the bit at one neighboring pivot is fixed. -/
structure NeedsReadable (w : OwnerPlan Z) : Prop where
  zero : ∀ i, Stable D i (w.zeroNeed i)
  one : ∀ i C, Stable D i (w.need i C)
  loss : ∀ i, number (Z i).code = 0 → ∀ {l} {δ : Mask A}, D.ht i < l → Shift D l δ →
    ∀ b C, D.stageMean i b C false
      (fun x s => |w.zeroNeed i (x+δ) s - w.zeroNeed i x s|) ≤ 1/16

namespace NeedsReadable
variable (hw : NeedsReadable w)
include hw

theorem stable_floor (i : J) (b : Bool) : Stable D i (w.floor i b) := by
  intro x y s t r
  have st := r.prior (readable_value (D:=D) i b)
  have e := r.prior (readable_eligible (Z i))
  have f := r.prior (readable_event (Z i) 33)
  simp only [OwnerPlan.floor,extendFee,st,hw.zero i r,hw.one i _ r,e,f]

theorem stable_slot (i : J) (b : Bool) : Stable D i (slotSourceF Z w.floor i b) := by
  intro x y s t r
  let fl : J → Bool → Draw J A := fun _ _ _ _ => w.floor i b y t
  have fixed : D.Readable (D.ht i + 1) (slotSourceF Z fl i b) :=
    readable_slotSourceF Z (fun _ _ => Readable.const _) i b
  simpa only [slotSourceF,slotFloorF,fl,hw.stable_floor i b r] using r.prior fixed

theorem stable_src (j i : J) (b : Bool) : Stable D i (w.src j i b) := by
  intro x y s t r
  unfold OwnerPlan.src freeMin
  rw [hw.stable_slot i b r,hw.stable_slot i b (r.flip j)]
end NeedsReadable

theorem earlyBounds_of_readable (reg : D.Regular) (hh : D.Distinct)
    (w : OwnerPlan Z) (hw : NeedsReadable w) : EarlyBounds w where
  early j P q _ _ _ := by
    have high : level D j = D.ht P.i := D.unique_top (D.height_top reg (hh.nz j))
      (D.repr_top _ _ P.lt P.left)
    have prep {k : J} (lt : D.ht k < D.ht P.i) (b : Bool) : Balanced D j (w.src P.i k b) := by
      have ltj := lt.trans P.top
      have lo : level D k < D.ht k :=
        D.lower_top (D.height_top reg (hh.nz _)) (D.mark_lower _)
      have ne : level D j ≠ level D k := by omega
      refine ⟨?_,fun x s => hw.stable_src _ _ _ (History.coin ltj x s)⟩
      intro δ z x s
      exact hw.stable_src _ _ _ (History.high z ltj ne x s)
    have l := prep (q.earlier.trans q.below) q.b
    have u := prep q.below q.c
    have read := (readable_event (Profile.single q) 33).mono P.top
    have e := balanced_of_early (early_of_readable read)
    constructor
    · intro δ z x s
      rw [panelExcess,panelExcess,clipSum,clipSum,e.1 z x s,u.1 z x s,l.1 z x s]
    intro x s
    rw [panelExcess,panelExcess,clipSum,clipSum,e.2 x s,u.2 x s,l.2 x s]

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.earlyBounds_of_readable
