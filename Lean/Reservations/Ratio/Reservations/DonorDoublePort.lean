import Reservations.DonorExtraD

/-!
# §13, a direct bound at a D,D edge above the upper mark

Both endpoints have the same lower index and complementary slots.
When the upper mark is zero, the lower mark is zero as well. One
of the endpoints sees a positive lower sign and absorbs this event.
The remaining singleton mass is bounded by homogeneous halving.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Switched
open Finset Parity Classical FixedShares SharedBits Isolated DonorGeometry EmptyRow LocalBits
set_option maxHeartbeats 3100000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct) (adj : Adj Z j k)
    (hp : Z j = .single p) (hq : Z k = .single q)

theorem opposite_sign (adj : Adj Z j k) (hp : Z j = .single p)
    (hit : live Z j k i b x s) (act : x (D.mark p.k) = 0) (low : x (D.mark p.i) = 0)
    (a : s p.i = p.b) : s p.k = !p.c := by
  by_contra bad
  have u : s p.k = p.c := by cases t : s p.k <;> cases e : p.c <;> simp_all
  have bit : x (D.value p.i p.b) = x (D.value p.k p.c) := by
    have h := hit.2.1.1
    rw [p.pair,map_add] at h
    exact add_right_cancel (h.trans (double_zero _).symm)
  have code := adj.facts.1.1
  rw [hp] at code
  apply hit.2.2.1
  left
  rw [hp]
  apply protected_of_identical _ (.inl code)
  rw [single_key]
  rcases binary (x (D.value p.k p.c)) with e|e <;>
    simp only [symbol,bit,a,u,act,low,e,decide_true] <;> decide

include reg hh adj hp
theorem absorb (hi : D.height (D.mark p.k) < D.ht p.i)
    (link : D.value i b = D.mark p.k + D.mark p.i) (hit : live Z j k i b x s)
    (act : x (D.mark p.k) = 0) (a : s p.i = p.b) : activeD Z j k x s := by
  have low := hit.2.1.2.2.2.2.1
  rw [link,map_add,act,zero_add] at low
  have u := opposite_sign adj hp hit act low a
  have lt := Third.below reg hh p hi link.symm
  have sum := Third.eq_pair p link.symm
  have rep : D.Represented (row p) := ⟨_,_,_,_,lt,sum⟩
  refine ⟨p,i,b,hp,rep,hi,hit,link,a,.inr ⟨fun t => hit.2.2.1 (.inl t),
    ⟨p.i,i,!p.b,b,lt,sum⟩,act,low,hit.2.1.2.2.2.1,?_⟩⟩
  have ne : s p.i ≠ !p.b := by rw [a]; cases p.b <;> decide
  simp only [evenSigns,ne,u,hit.2.1.2.2.2.2.2,decide_false,decide_true,pop]
  decide

include hq
theorem double_1024 (hi : D.height (D.mark p.k) < D.ht p.i)
    (same : p.i = q.i) (opp : p.b = !q.b)
    (e : D.mark j = D.mark k + D.value i b) :
    ticks D (remainder Z (used Z) j k i b) ≤ 1024 := by
  have link : D.value i b = D.mark p.k + D.mark p.i := by
    have sum := EmptyRow.lower_sum reg hh adj p q e
    have lo : D.value q.i q.b = D.value p.i (!p.b) := by rw [same,opp,Bool.not_not]
    rw [lo] at sum
    rw [←cancel_left sum,row,add_assoc,D.partner]
  obtain ⟨up,_⟩ := upper_opposite reg hh adj p q
  apply le_trans _ (EmptyRow.inactive_limit reg hh adj e p.k)
  apply ticks_mono
  intro x s hit
  refine ⟨hit.1,fun act => ?_⟩
  by_cases a : s p.i = p.b
  · exact hit.2.1 (.inr (absorb reg hh adj hp hi link hit.1 act a))
  rw [same,opp] at a
  have sq : s q.i = q.b := by cases t : s q.i <;> cases z : q.b <;> simp_all
  rw [same,up] at link hi
  rw [up] at act
  exact hit.2.2 (.inr (absorb reg hh adj.symm hq hi link hit.1.swap act sq))

end Reservations.Selection.System.Transfer.Switched
#print axioms Reservations.Selection.System.Transfer.Switched.double_1024
