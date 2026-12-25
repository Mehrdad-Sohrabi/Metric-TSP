import Reservations.TransferDemands

/-!
# Locality of the primary tests and of the neighboring credits

The mark-top tests read the two donor planes, including in a double
layout. They do not inspect the owner's fresh bit. The only additional
information entering the maximum charge is the numerical share.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j i k : J} {n : ℕ}
    (reg : D.Regular) (hh : D.Distinct)
include reg hh

theorem top_le (j : J) : level D j < D.ht j :=
  D.lower_top (D.height_top reg (hh.nz j)) (D.mark_lower j)

theorem mark_at {j : J} (lt : level D j < n) :
    D.Readable n (fun x (_ : J → Bool) => x (D.mark j) = 0) :=
  ((Readable.mask (D := D) (D.height_top reg (hh.nz j)).1).comp (fun x => x = 0)).mono lt

theorem three_top {l : J} {b c e : Bool} (ik : i ≠ k) (il : i ≠ l) (kl : k ≠ l)
    (eq : D.mark j = D.value i b + (D.value k c + D.value l e)) :
    D.ht i ≤ level D j ∧ D.ht k ≤ level D j ∧ D.ht l ≤ level D j := by
  have ht : D.Top (level D j) (D.mark j) := D.height_top reg (hh.nz j)
  have hik : D.ht i ≠ D.ht k := fun h => ik (D.inj h)
  have hil : D.ht i ≠ D.ht l := fun h => il (D.inj h)
  have hkl : D.ht k ≠ D.ht l := fun h => kl (D.inj h)
  by_cases hi : D.ht k < D.ht i ∧ D.ht l < D.ht i
  · have T := top_add_below (D.top i b)
      (D.below_add (value_below_of_lt (D := D) c hi.1) (value_below_of_lt (D := D) e hi.2))
    rw [← eq] at T
    have := D.unique_top T ht
    omega
  by_cases hk : D.ht i < D.ht k ∧ D.ht l < D.ht k
  · have T := top_add_below (D.top k c)
      (D.below_add (value_below_of_lt (D := D) b hk.1) (value_below_of_lt (D := D) e hk.2))
    rw [show D.value k c + (D.value i b + D.value l e) = D.mark j by rw [eq]; abel] at T
    have := D.unique_top T ht
    omega
  have hl : D.ht i < D.ht l ∧ D.ht k < D.ht l := by omega
  have T := top_add_below (D.top l e)
    (D.below_add (value_below_of_lt (D := D) b hl.1) (value_below_of_lt (D := D) c hl.2))
  rw [show D.value l e + (D.value i b + D.value k c) = D.mark j by rw [eq]; abel] at T
  have := D.unique_top T ht
  omega

theorem protected_at (lt : level D j < n) (p : D.Profile j) :
    D.Readable n (fun x s => p.protectedAt x s) := by
  have ht : D.Top (level D j) (D.mark j) := D.height_top reg (hh.nz j)
  cases p with
  | empty no =>
    apply Readable.of_eq (Readable.const False)
    intro x s
    norm_num [Profile.protectedAt,protectedPair,code_empty]
  | single q =>
    have hi := D.unique_top (D.repr_top q.c q.b q.earlier (q.pair.trans (add_comm _ _))) ht
    have hk : D.ht q.k < n := by omega
    have hl : D.ht q.i < n := q.earlier.trans hk
    exact Readable.of_eq ((readable_symbol_le (D:=D) hl q.b).comp₂
      (readable_symbol_le (D:=D) hk q.c)
      (fun a b => protectedPair (number (Profile.single q).code) (10*a+b)))
      (fun x s => by unfold Profile.protectedAt;rw [single_key])
  | double p =>
    have hi := D.unique_top (D.repr_top p.d p.b p.lt p.left) ht
    have hk : D.ht p.i < n := by omega
    have h := (((readable_symbol_le (D:=D) hk p.d).comp₂
      (readable_symbol_le (D:=D) (p.lt.trans hk) p.b) (fun u v => 1000*u+100*v)).comp₂
      (readable_symbol_le (D:=D) hk (!p.d)) (fun t v => t+10*v)).comp₂
      (readable_symbol_le (D:=D) (p.lt'.trans hk) p.c) (· + ·)
    exact Readable.of_eq (h.comp (protectedPair (number (Profile.double p).code)))
      (fun x s => by unfold Profile.protectedAt;rw [p.labels])

theorem full_at (lt : level D j < n) :
    D.Readable n (fun x (_ : J → Bool) => full D j x) := by
  refine Readable.of_eq ((mark_at reg hh lt).comp₂ (Readable.exists' fun M =>
    Readable.exists' fun b => ?_) And) (fun _ _ => rfl)
  refine Readable.static_and fun top => ?_
  have eq : D.ht M = level D j := D.unique_top top (D.height_top reg (hh.nz j))
  have hm := D.below_add (show D.Below n (D.mark j) from
    fun l hl => top.1 l (by omega)) (value_below_of_lt (D:=D) (m:=M) b (by omega))
  exact ((Readable.mask hm).comp (fun x => x = 0)).comp₂
    (readable_markZero (D:=D) (i:=M) (n:=n) (by omega)) And

theorem triple_at (lt : level D j < n) :
    D.Readable n (fun x s => D.TripleEvent x s j) := by
  refine Readable.of_eq ((mark_at reg hh lt).comp₂ (Readable.exists' fun i =>
    Readable.exists' fun k => Readable.exists' fun l => Readable.exists' fun b =>
    Readable.exists' fun c => Readable.exists' fun e => ?_) And) (fun _ _ => rfl)
  refine Readable.static_and fun h1 => Readable.static_and fun h2 => Readable.static_and
    fun h3 => Readable.static_and fun eq => ?_
  obtain ⟨li, lk, ll⟩ := three_top reg hh h1 h2 h3 eq
  have ri := readable_markZero (D := D) (i := i) (n := n) (by omega)
  have rk := readable_markZero (D := D) (i := k) (n := n) (by omega)
  have rl := readable_markZero (D := D) (i := l) (n := n) (by omega)
  have ci := Readable.coin (D := D) (i := i) (n := n) (by omega)
  have ck := Readable.coin (D := D) (i := k) (n := n) (by omega)
  have cl := Readable.coin (D := D) (i := l) (n := n) (by omega)
  have hc := (ci.comp₂ ck Prod.mk).comp₂ cl (fun q t =>
    Even (pop (decide (q.1 = b)) + pop (decide (q.2 = c)) + pop (decide (t = e))))
  exact Readable.of_eq (ri.comp₂ (rk.comp₂ (rl.comp₂ hc And) And) And) (fun _ _ => rfl)

theorem upfront_at (Z : D.Family) (lt : level D j < n) :
    D.Readable n (fun x s => upfront Z j x s) :=
  (Readable.const (number (Z j).code = 0)).comp₂
    ((full_at reg hh lt).comp₂ (triple_at reg hh lt) Or) And

theorem funded_at (Z : D.Family) (lt : D.ht j < n) (b : Bool) :
    D.Readable n (fun x s => funded Z j b x s) := by
  have hr := (readable_booked Z j b).mono lt
  have hc := Readable.coin (D:=D) lt
  have he (k : ℕ) := (readable_event (Z j) k).mono lt
  have hj := (he 5565).comp₂ (he 6555) (· + ·)
  have cap := (((he 55).comp₂ (he 33) Prod.mk).comp₂ hj Prod.mk).comp₂ hc
    (fun t c => if number (Z j).code = 100 then
      if c = b then t.1.1 else t.1.2
      else if number (Z j).code / 10 = 31 ∧ c = b then t.2 else 0)
  have credit : D.Readable n (fun x s => 1 ≤ slotCredit Z j b x s) :=
    Readable.of_eq (hr.comp₂ cap (fun t y => 1 ≤ max 0 (6/5 * (t + 1/6) - y)))
      (fun x s => by simp [slotCredit,rawPayment,Profile.rebateCap,Profile.jointC])
  exact credit.comp₂ ((hc.comp (fun c => c ≠ b)).comp₂
    (upfront_at reg hh Z ((top_le reg hh j).trans lt)) And) Or

theorem outstanding_at (Z : D.Family) (lt : level D j < n) :
    D.Readable n (fun x s => outstanding Z j x s) := by
  refine Readable.of_eq ((mark_at reg hh lt).comp₂ (Readable.exists' fun i =>
    Readable.exists' fun k => Readable.exists' fun l => Readable.exists' fun b =>
    Readable.exists' fun c => Readable.exists' fun e => ?_) And) (fun _ _ => rfl)
  refine Readable.static_and fun h1 => Readable.static_and fun h2 => Readable.static_and
    fun h3 => Readable.static_and fun eq => ?_
  obtain ⟨li, lk, ll⟩ := three_top reg hh h1 h2 h3 eq
  have ri := readable_markZero (D := D) (i := i) (n := n) (by omega)
  have rk := readable_markZero (D := D) (i := k) (n := n) (by omega)
  have rl := readable_markZero (D := D) (i := l) (n := n) (by omega)
  have ci := Readable.coin (D := D) (i := i) (n := n) (by omega)
  have ck := Readable.coin (D := D) (i := k) (n := n) (by omega)
  have cl := Readable.coin (D := D) (i := l) (n := n) (by omega)
  have hc := (ci.comp₂ ck Prod.mk).comp₂ cl (fun q t =>
    Even (pop (decide (q.1 = b)) + pop (decide (q.2 = c)) + pop (decide (t = e))))
  have bf := ((funded_at reg hh Z (li.trans_lt lt) b).comp Not).comp₂
    (((funded_at reg hh Z (lk.trans_lt lt) c).comp Not).comp₂
      ((funded_at reg hh Z (ll.trans_lt lt) e).comp Not) And) And
  exact Readable.of_eq (ri.comp₂ (rk.comp₂ (rl.comp₂ (hc.comp₂ bf And) And) And) And)
    (fun _ _ => rfl)
end Reservations.Selection.System.Transfer
