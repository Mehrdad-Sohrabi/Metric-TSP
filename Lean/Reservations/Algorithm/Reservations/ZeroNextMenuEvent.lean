import Reservations.DonorNextPairedLink
import Reservations.PrimaryLocalExceptional
/-!
# §13. The exact primary tests on one low, unpaired residual

Use the strict test only when there is an owner. When the upper mark
is unrepresented, the opposite slot is already paid at a full test
and at the indicated sign of the lower slot.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
set_option maxHeartbeats 4300000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {q : D.SinglePair j} {B : RowPair D (row q)}
    (reg : D.Regular) (hh : D.Distinct)


def accept (o block : Bool) (u h c f d : F) (p a w b : Bool) :=
  !ownCover (u+c) d p a &&
  ((o && decide (u+c=0) && !p && !prior u h f w b) ||
    (decide (h=0) && decide (f=0) && ((!p) == (w != b)) &&
      !(block && p && ((decide (d=0) && !a) || decide (u=0)))))

def countEvent (o block : Bool) (z : Bits) (v : F) (s : Signs) : ℕ :=
  if accept o block (z 0+z 2) v (z 2) (z 3) (z 1) (s 0) (s 1) (s 2) (s 3) then 1 else 0

variable {x : Mask A} {s : J → Bool} (B : RowPair D (row q))
    (lt : D.ht q.i < D.ht B.u) (no : ¬paired q)
    (once : ¬twice D (row q)) (hz : Z j = .single q)

include hh lt no in
theorem paid_full (un : ¬D.Represented (D.mark q.k))
    (ev : openTriple Z q B.u B.t B.a B.b x s) (np : s q.k = q.c)
    (active : x (D.value B.u B.a) = 0) : False := by
  have ns : s q.k ≠ !q.c := by rw [np];cases q.c <;> decide
  obtain ⟨upper,mk,_,_,off,_⟩ := ev
  exact off (.inr ⟨ns,no_code un,.inl ⟨upper,B.u,B.a,(OneLow.panel B lt no).top,
    by rw [map_add,upper,active,zero_add],mk⟩⟩)

include hh lt no once hz in
theorem realized {block : Bool} (un : block = true → ¬D.Represented (D.mark q.k))
    (ev : preliminary Z q x s) (hp : x (D.value q.k q.c) = x (row q))
    (ha : x (D.value q.i q.b) = x (row q)) :
    countEvent (decide (owned q)) block (observe (OneLow.basis B) x)
      (x (D.mark B.u)) (OneHigh.read B s) = 1 := by
  have hrow : x (row q) = x (D.value B.u B.a) + x (D.value B.t B.b) :=
    (congrArg x B.eq).trans (map_add _ _ _)
  have up : x (D.value q.i q.b) + x (D.value B.t B.b) = x (D.value B.u B.a) := by
    rw [ha,hrow,add_assoc,double_zero,add_zero]
  have act := active_test Z q ev
  unfold countEvent accept
  rw [show observe (OneLow.basis B) x 0 + observe (OneLow.basis B) x 2 = _ from up]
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
    have yes : owned q := ⟨y,owner.symm⟩
    left
    rw [decide_eq_true yes,Bool.true_and]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (hrow.symm.trans mark),bool_neg (fun h => sign (of_decide_eq_true h))⟩,
      bool_neg (fun e => off (strict_paid hh Z B once owner.symm x s mark e))⟩
  rw [B'.unique_single hh once B] at h
  right
  have sg := h.2.2.2.1
  unfold evenSigns at sg
  rw [flip_flag] at sg
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.2.1,decide_eq_true h.2.2.1⟩,
      beq_iff_eq.mpr (parity₁ _ _ _ sg)⟩,bool_neg ?_⟩
  change (block && decide (s q.k = q.c) && ((decide (x (D.mark q.i) = 0) &&
    !(decide (s q.i = q.b))) || decide (x (D.value B.u B.a) = 0))) = true → False
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    decide_eq_false_iff_not]
  rintro ⟨⟨yes,np⟩,⟨d,negative⟩|u⟩
  · exact LowerPanel.exclude (B:=B) lt ((OneLow.panel B lt no).distinct hh) h (un yes) np d negative
  exact paid_full hh B lt no (un yes) h np u

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne

#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne.realized
