import Reservations.PaperLowCharacters

/-!
# Consistency of the second C event

With a represented upper donor its lower witness w satisfies
C+J=a+w. Unless J=C+D₀ its index differs from the owner of a.
Barring the two exceptional forms of h_w the C bit is fair given
a=D₀=J=h_w=0. This gives the disjoint positive C contribution.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowPanel
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {q : D.SinglePair j} (S : LowPanel q) {p : D.SinglePair q.k}

def anomaly (p : D.SinglePair q.k) :=
  D.mark p.i = D.value S.t S.e + D.value q.i (!q.b) ∨
  D.mark p.i = D.value S.t S.e + D.mark q.i

theorem witness (pk : p.k = S.k) (pc : p.c = !S.d) :
    D.value S.t S.e + D.mark S.k = D.value p.i p.b + D.value q.i q.b := by
  have e := p.pair.trans (add_comm _ _)
  rw [pk,pc] at e
  have h := add_left_cancel (S.complement.symm.trans e)
  rw [←h,add_assoc,double_zero,add_zero]

theorem witness_ne (hh : D.Distinct) (ne : ¬S.exceptional) (pk : p.k = S.k) (pc : p.c = !S.d) :
    p.i ≠ q.i := by
  intro same
  have e := S.witness pk pc
  rw [same] at e
  by_cases h : p.b = q.b
  · rw [h,double_zero] at e
    exact hh.sep _ _ _ (zero_sum e).symm
  rw [bool_neP h,add_comm (D.value q.i _),D.partner] at e
  exact ne e

theorem outside_W (hh : D.Distinct) (ne : ¬S.exceptional)
    (pk : p.k = S.k) (pc : p.c = !S.d) :
    outside_two (D.value S.t S.e + D.mark S.k) (D.value q.i q.b) (D.mark q.i) ∧
    outside_two (D.value S.t S.e + D.mark S.k + D.mark p.i) (D.value q.i q.b) (D.mark q.i) := by
  have h := S.witness_ne hh ne pk pc
  rw [S.witness pk pc,add_right_comm (D.value p.i _),D.mark_partner]
  exact ⟨(outside_slot hh q h p.b).add₁,(outside_slot hh q h (!p.b)).add₁⟩

theorem outside_WH (hh : D.Distinct) (pk : p.k = S.k) (pc : p.c = !S.d)
    (ok : ¬S.anomaly p) :
    outside_two (D.value S.t S.e + D.mark p.i) (D.value q.i q.b) (D.mark q.i) := by
  refine outside_plane q (fun h => hh.sep _ _ _ (zero_sum h).symm) ?_ ?_ ?_
  · intro e
    have v := S.witness pk pc
    rw [←e,add_comm (D.value p.i _),add_right_comm (D.value S.t S.e),
      add_assoc,D.mark_partner] at v
    exact hh.sep _ _ _ (add_left_cancel v)
  · intro e
    exact ok (.inr (by rw [←e,←add_assoc,double_zero,zero_add]))
  intro e
  exact ok (.inl (by rw [←e,←add_assoc,double_zero,zero_add]))

def extra (p : D.SinglePair q.k) (x : Mask A) :=
  x (D.value S.t S.e) = 1 ∧ x (D.mark S.k) = 0 ∧ x (D.mark p.i) = 0

variable [Fintype J]
theorem extra_mass (reg : D.Regular) (hh : D.Distinct) (ne : ¬S.exceptional)
    (pk : p.k = S.k) (pc : p.c = !S.d) (ok : ¬S.anomaly p) :
    1/32 ≤ D.E 0 (fun x => lowMask q 0 x * ind (S.extra p x)) := by
  obtain ⟨first,last⟩ := S.outside_W hh ne pk pc
  have exactHalf := fair_after_four reg (D.value_below q.i q.b) (D.mark_below q.i)
    (D.mark_below S.k) (D.mark_below p.i) (D.value_below S.t S.e)
    (outside_slot hh q (S.distinct hh) S.e) first (S.outside_WH hh pk pc ok) last
  have base : D.E 0 (fun x => miss (D.value q.i q.b) x * miss (D.mark q.i) x) = 1/4 :=
    lowMask_mass reg hh q 0
  have half₁ := D.E_halving_two reg.complete (D.value_below q.i q.b) (D.mark_below q.i)
    (D.mark_below S.k)
  have half₂ := D.E_halving_three reg.complete (D.value_below q.i q.b) (D.mark_below q.i)
    (D.mark_below S.k) (D.mark_below p.i)
  let f (x : Mask A) := miss (D.value q.i q.b) x * miss (D.mark q.i) x *
    miss (D.mark S.k) x * miss (D.mark p.i) x
  have e (x : Mask A) : lowMask q 0 x * ind (S.extra p x) =
      f x - f x * miss (D.value S.t S.e) x := by
    rcases binary (x (D.value S.t S.e)) with h|h
    · simp [lowMask,extra,f,miss,h,ind]
    simp [lowMask,extra,f,miss,h,ind_and,mul_assoc,show ind False = 0 by simp [ind]]
  unfold f at e
  rw [funext e,D.E_sub,exactHalf]
  linarith only [half₁,half₂,base]

end Reservations.Selection.System.Transfer.LowPanel
