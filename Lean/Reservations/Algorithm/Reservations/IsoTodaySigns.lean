import Reservations.IsoTodayMask
import Reservations.Early

/-!
# §13, orientation probabilities for the two active triples

At a fixed mask the upper sign balances either test. At least one lower
sign belongs to neither the singleton nor the other triple, and toggles
only its own test. This argument also allows the singleton to be at the
index of the other lower slot.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {j y i : J} {b : Bool} {q : D.SinglePair j}

theorem halves (D : System I J A) (k : J) (g f : Draw J A)
    (eq : ∀ x s, g x s + g x (flip k s) = f x s) :
    D.mean g = D.mean f / 2 := by
  have h := congrArg D.mean (funext fun x => funext fun s => eq x s)
  rw [D.mean_add, D.mean_flip] at h
  linarith only [h]

def parity (B : LowerPair q) (s : J → Bool) :=
  decide (s q.k = !q.c) = (decide (s B.u = B.a) != decide (s B.t = B.b))

def ticket (B : LowerPair q) (i : J) (b : Bool) (x : Mask A) (s : J → Bool) :=
  test B i b x ∧ s i = b ∧ parity B s

variable (B C : LowerPair q)

theorem flip_upper (s : J → Bool) : parity B (flip q.k s) ↔ ¬ parity B s := by
  have h : ∀ d f g : Bool, (decide ((!d) = !f) = g) ↔ ¬ (decide (d = !f) = g) := by decide
  simp only [parity,flip,ite_true,ite_eq_right (index_ne (pivot_low B)).symm,
    ite_eq_right (index_ne (B.lt.trans (pivot_low B))).symm,h]

theorem flip_lower (s : J → Bool) : parity B (flip B.t s) ↔ ¬ parity B s := by
  have h : ∀ u v d f : Bool,
      u = (v != decide ((!d)=f)) ↔ ¬ u = (v != decide (d=f)) := by decide
  simp only [parity,flip,ite_true,ite_eq_right (index_ne B.lt),
    ite_eq_right (index_ne (B.lt.trans (pivot_low B))),h]

theorem ticket_prob (lt : D.ht i < D.ht q.k) (b : Bool) :
    D.mean (fun x s => ind (ticket B i b x s)) =
      D.E 0 (fun x => ind (test B i b x)) / 4 := by
  have h := halves D q.k (fun x s => ind (ticket B i b x s))
    (fun x s => ind (test B i b x) * ind (s i = b)) (by
      intro x s
      simp only [ticket,flip_upper,show flip q.k s i = s i by simp [flip,(index_ne lt).symm]]
      by_cases a : parity B s <;> by_cases d : s i = b <;> simp [a,d,ind])
  rw [h,D.coin_half]
  ring

theorem split_ticket (lt : D.ht i < D.ht q.k) (b : Bool)
    (u : C.u = B.u) (t : C.t ≠ B.t) (fresh : i ≠ B.t) :
    D.mean (fun x s => ind (ticket B i b x s ∧ ticket C i b x s)) ≤
      D.mean (fun x s => ind (ticket C i b x s)) / 2 := by
  have fix (x : Mask A) (s : J → Bool) :
      ticket C i b x (flip B.t s) ↔ ticket C i b x s := by
    have sep : C.u ≠ B.t := u ▸ index_ne B.lt
    simp only [ticket,parity,flip,ite_eq_right fresh,ite_eq_right t,ite_eq_right sep,
      ite_eq_right (index_ne (B.lt.trans (pivot_low B)))]
  let other := fun x s => ind (ticket B i b x s ∧ ticket C i b x s)
  let paid := fun x s => ind (ticket C i b x s)
  have h : D.mean (fun x s => other x s + other x (flip B.t s)) ≤ D.mean paid := by
    apply D.mean_mono
    intro x s
    unfold other paid
    rw [fix]
    by_cases p : parity B s
    · have off : ¬ticket B i b x (flip B.t s) := fun h => (flip_lower B s).mp h.2.2 p
      rw [show ind (ticket B i b x (flip B.t s) ∧ ticket C i b x s) = 0 from
        (by simp [ind,off]),add_zero]
      exact ind_imp And.right
    have off : ¬ticket B i b x s := fun h => p h.2.2
    rw [show ind (ticket B i b x s ∧ ticket C i b x s) = 0 from
      (by simp [ind,off]),zero_add]
    exact ind_imp And.right
  rw [D.mean_add,D.mean_flip] at h
  change D.mean other ≤ D.mean paid / 2
  linarith only [h]

theorem lower_distinct (hh : D.Distinct) (u : C.u = B.u) (bit : C.a = !B.a) :
    C.t ≠ B.t := by
  intro k
  have pair := B.eq.symm.trans C.eq
  rw [u,bit,k] at pair
  by_cases eq : C.b = B.b
  · rw [eq] at pair
    exact separate hh _ _ (add_right_cancel pair)
  have neq : C.b = !B.b := by cases h : C.b <;> cases h' : B.b <;> simp_all
  rw [neq,← D.mark_partner B.u,← D.mark_partner B.t] at pair
  have same : D.mark B.u = D.mark B.t := by
    have e : D.value B.u B.a + D.value B.t B.b =
        D.value B.u B.a + D.value B.t B.b + (D.mark B.u + D.mark B.t) :=
      pair.trans (add_add_add_comm _ _ _ _)
    exact add_right_cancel ((add_left_cancel (e.symm.trans (add_zero _).symm)).trans (double_zero (D.mark B.t)).symm)
  exact index_ne B.lt (hh.inj same)

theorem union_prob [Fintype I] (reg : D.Coordinates) (hh : D.Distinct)
    (bd : Boundary q y i b) {l : I → V × V} (hg : Represents l D.raw univ)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (w : W q = D.value i (!b))
    (u : C.u = B.u) (bit : C.a = !B.a) :
    3/1024 ≤ D.mean (fun x s => ind (ticket B i b x s ∨ ticket C i b x s)) := by
  let A₁ := fun x s => ind (ticket B i b x s)
  let A₂ := fun x s => ind (ticket C i b x s)
  let J₀ := fun x s => ind (ticket B i b x s ∧ ticket C i b x s)
  have a := probability_test reg hh B C bd hg top w u bit
  have c := probability_test reg hh C B bd hg top w u.symm (by rw [bit,Bool.not_not])
  have b₁ : 1/512 ≤ D.mean A₁ := by unfold A₁; rw [ticket_prob B bd.earlier];linarith only [a]
  have b₂ : 1/512 ≤ D.mean A₂ := by unfold A₂; rw [ticket_prob C bd.earlier];linarith only [c]
  have eq : (fun x s => ind (ticket B i b x s ∨ ticket C i b x s)) =
      fun x s => A₁ x s + A₂ x s - J₀ x s := by
    funext x s
    by_cases m : ticket B i b x s <;> by_cases n : ticket C i b x s <;>
      norm_num [A₁,A₂,J₀,ind,m,n]
  rw [eq,D.mean_sub,D.mean_add]
  have ne := lower_distinct B C hh u bit
  by_cases h : i = B.t
  · have other : i ≠ C.t := h.symm ▸ ne.symm
    have k := split_ticket C B bd.earlier b u.symm ne.symm other
    have comm (x s) : (ticket C i b x s ∧ ticket B i b x s) ↔
        ticket B i b x s ∧ ticket C i b x s := and_comm
    simp only [comm] at k
    change D.mean J₀ ≤ D.mean A₁ / 2 at k
    linarith only [k,b₁,b₂]
  have k : D.mean J₀ ≤ D.mean A₂/2 := split_ticket B C bd.earlier b u ne h
  linarith only [k,b₁,b₂]

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.union_prob
