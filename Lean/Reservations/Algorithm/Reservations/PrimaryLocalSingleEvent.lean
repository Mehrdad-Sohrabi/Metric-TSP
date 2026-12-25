import Reservations.PrimaryLocalSingleGeometry
import Reservations.TransferStrictOwner
/-!
# Strict and triple events with a unique residual pair
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.OneHigh
open Finset Parity Classical LocalBits UpperPanel
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family} {x : Mask A} {s : J → Bool}
    (B : RowPair D (row q)) (hh : D.Distinct) (lt : D.ht B.u < D.ht q.i)
    (once : ¬twice D (row q)) (hz : Z j = .single q)

def ids := ![q.k,q.i,B.u,B.t]
def tags := ![q.c,q.b,B.a,B.b]
def read (s : J → Bool) : Signs := fun i => decide (s (ids B i) = tags B i)
def value (w : Bits) := w 0 + w 2
theorem row_read (x : Mask A) : x (row q) = value (observe (rows B) x) :=
  (congrArg x B.eq).trans (map_add _ _ _)

include lt in
theorem signs_inj : Function.Injective (ids B) := by
  have h := q.earlier
  have a := B.lt
  intro i j he
  have e := congrArg D.ht he
  fin_cases i <;> fin_cases j <;> simp [ids] at e ⊢ <;> omega

include hh once hz
theorem realized (ev : preliminary Z q x s)
    (hp : x (D.value q.k q.c) = x (row q)) (ha : x (D.value q.i q.b) = x (row q)) :
    hit (observe (rows B) x) (x (D.mark q.i)) (read B s) = 1 := by
  have hrow : x (row q) = x (D.value B.u B.a) + x (D.value B.t B.b) :=
    (congrArg x B.eq).trans (map_add _ _ _)
  have act := active_test Z q ev
  unfold hit pass
  apply ite_eq_left
  refine Bool.and_eq_true_iff.mpr ⟨bool_neg (fun cover => ev.1 ?_),Bool.or_eq_true_iff.mpr ?_⟩
  · rw [hz]
    exact owner_paid q x s (hp.trans hrow) (ha.trans hrow) act cover
  rcases ev.2 with ⟨pc,y,owner,off⟩|⟨B',h⟩
  · have mark : x (row q) = 0 := by
      have e := pc.2.1
      rw [←D.mark_partner,map_add,act,add_zero] at e
      exact hp.symm.trans e
    have sign : s q.k ≠ q.c := fun he => (show ∀ b : Bool, b ≠ !b by decide) q.c (he.symm.trans pc.2.2)
    left
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (hrow.symm.trans mark),bool_neg (fun h => sign (of_decide_eq_true h))⟩,
      bool_neg (fun e => off (strict_paid hh Z B once owner.symm x s mark e))⟩
  rw [B'.unique_single hh once B] at h
  right
  have sg := h.2.2.2.1
  unfold evenSigns at sg
  rw [flip_flag] at sg
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.2.1,decide_eq_true h.2.2.1⟩,
    beq_iff_eq.mpr (parity₁ _ _ _ sg)⟩

#print axioms realized
end Reservations.Selection.System.Transfer.OneHigh
