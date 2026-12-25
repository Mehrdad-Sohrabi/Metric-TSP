import Reservations.TransferLocal

/-!
# Shares depending on the two endpoint states

The neighboring owner may occur later in the order. Its state is
the zero test at its fixed slot. Numerical changes of the shares at
a type-zero mark have magnitude at most 2/3, as follows from the
initial half-share bound and the limit on the state correction.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1550000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {i j k : J} {b : Bool}
    {x y : Mask A} {s t : J → Bool}

def Prior (D : System I J A) (j : J) (x y : Mask A) (s t : J → Bool) :=
  ∀ {B : Type} {f : Mask A → (J → Bool) → B}, D.Readable (D.ht j + 1) f → f x s = f y t

structure StateRule (Z : D.Family) (S : D.DrawShares) : Prop where
  fixed : ∀ j k i b, D.mark j = D.mark k + D.value i b → level D k = level D j →
    ∀ x y s t, Prior D j x y s t → x (D.value k false) = y (D.value k false) →
      S.σ j k i b x s = S.σ j k i b y t
  swing : ∀ j k i b, D.mark j = D.mark k + D.value i b → level D k = level D j →
    number (Z j).code = 0 → ∀ x y s t, Prior D j x y s t →
      |S.σ j k i b x s - S.σ j k i b y t| ≤ 2/3

namespace Allocation
variable (u : Allocation Z) (reg : D.Regular) (hh : D.Distinct)
    (rule : StateRule Z u.S)
include reg hh rule

theorem edge_moves (r : J × J × Bool)
    (past : Prior D j x y s t)
    (ne : u.edgeCharge j r x s ≠ u.edgeCharge j r y t) :
    level D r.1 = level D j ∧ D.PairEventAt y t j r.1 r.2.1 r.2.2 ∧
    x (D.value r.1 false) ≠ y (D.value r.1 false) ∧
    (number (Z j).code = 0 → |u.edgeCharge j r x s - u.edgeCharge j r y t| ≤ 2/3) := by
  obtain ⟨k,i,b⟩ := r
  change u.edgeCharge j (k,i,b) x s ≠ u.edgeCharge j (k,i,b) y t at ne
  by_cases eq : D.mark j = D.mark k + D.value i b
  swap
  · exact (ne (by simp [edgeCharge,PairEventAt,eq])).elim
  rcases lt_or_ge (level D j) (level D k) with lt|ge
  · exact (ne (by simp [edgeCharge,u.later _ _ _ _ eq lt])).elim
  have hi := seen_from_higher reg hh eq ge
  have vj := top_le reg hh j
  have vk := ge.trans_lt vj
  have test : D.Readable (D.ht j) (fun x s => D.PairEventAt x s j k i b) :=
    (readable_markZero le_rfl).comp₂ ((mark_at reg hh vk).comp₂
      ((Readable.const (D.mark j = D.mark k + D.value i b)).comp₂ (readable_positive hi b) And) And) And
  have check := test.comp₂ (((protected_at reg hh vk (Z k)).comp Not).comp₂
    (chargeable_at reg hh Z vj vk) And) And
  have same := past (check.mono (Nat.le_succ _))
  dsimp only [edgeCharge] at ne ⊢
  simp only [same] at ne ⊢
  split at ne
  next h =>
    have tie := ge.eq_or_lt.resolve_right fun hl => ne
      ((u.higher ((past (test.mono (Nat.le_succ _))).symm ▸ h.1) hl).trans (u.higher h.1 hl).symm)
    exact ⟨tie,h.1,fun hk => ne (rule.fixed _ _ _ _ eq tie _ _ _ _ past hk),
      fun h0 => by rw [ite_eq_left h,ite_eq_left h];exact rule.swing _ _ _ _ eq tie h0 _ _ _ _ past⟩
  exact (ne rfl).elim

theorem state_read (a : Tickets D) (j : J) : Stable D j (u.due a j) := by
  intro x y s t r
  have le := (top_le reg hh j).trans_le (Nat.le_succ _)
  by_cases un : unmarked D j
  · rw [due,due,ite_eq_left un,ite_eq_left un]
    exact r.prior ((a.read reg hh un).mono (by omega))
  have eq : u.edgeMax j x s = u.edgeMax j y t := by
    apply iSup_congr
    intro i
    by_contra no
    obtain ⟨tie,_,diff,_⟩ := u.edge_moves reg hh rule i r.prior no
    exact diff (r.states _ tie)
  have off := r.prior (protected_at reg hh le (Z j))
  have main' := r.prior (main_at reg hh Z (j:=j) (Nat.le_succ _))
  rw [due,due,ite_eq_right un,ite_eq_right un,eq,off,main']

end Allocation
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.Allocation.state_read
