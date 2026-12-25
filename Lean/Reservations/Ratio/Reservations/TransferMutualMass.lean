import Reservations.TransferTicketMass
import Reservations.PaperPositive

/-!
# An equal-top pair with a marked top

When the common top owner has mark bit one, the paired singleton
is positive in C on one eighth of the joint panel. This is disjoint
from the full type-zero regime, which costs two homogeneous tests.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M N : J} {d : Bool}
    (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
    (e : D.mark q.k + D.mark q.i = D.value M d)
    (top : D.Top (D.ht N) (D.mark q.k)) (low : D.ht M < D.ht N)

def mutualHit {D : System I J A} (M N : J) (d : Bool) : Draw J A := fun x s =>
  ind (x (D.mark M) = 0 ∧ x (D.mark N) ≠ 0 ∧ s M = d)

theorem mutual_at {n : ℕ} (l : D.ht M < n) (h : D.ht N ≤ n) (d : Bool) :
    D.Readable n (mutualHit (D:=D) M N d) :=
  ((readable_markZero l.le).comp₂ (((readable_markZero h).comp Not).comp₂
     ((Readable.coin l).comp (fun b => b = d)) And) And).comp ind

include reg hh e top low in
theorem mutual_mass :
    1/32 ≤ D.mean (fun x s => miss (D.mark q.k) x *
      (miss (D.mark q.i) x * mutualHit (D:=D) M N d x s)) := by
  let R (x : Mask A) := miss (D.value M d) x * miss (D.mark M) x * miss (D.mark N) x
  have ne : M ≠ N := fun h => low.ne (congrArg D.ht h)
  have hR : D.E 0 R = 1/8 := D.fair_three_row hh reg.complete
    (D.value_below M d) (D.slot_ne M d) (hh.sep M M d).symm (hh.sep N M d).symm ne
    (by rw [D.mark_partner];exact hh.sep _ _ _)
  have early : D.Earlier (D.ht N) R := by
    have v : D.Below (D.ht N) (D.value M d) := fun l hl => (D.top M d).1 _ (low.trans_le hl)
    have m : D.Below (D.ht N) (D.mark M) := fun l hl => D.mark_lower M _ (low.le.trans hl)
    intro l hl x
    unfold R
    rw [D.earlier_miss v l hl,D.earlier_miss m l hl,D.earlier_miss (D.mark_lower N) l hl]
  have cost := D.fair_draw top (D.bound N) early
  rw [hR] at cost
  have pair : D.E 0 (fun x => miss (D.mark q.k) x * miss (D.mark q.i) x) = 1/4 :=
    D.fair_two hh reg.complete (fun h => q.earlier.ne (congrArg D.ht h.symm))
  have bonus := D.E_halving_two reg.complete (D.mark_below q.k) (D.mark_below q.i)
    (D.mark_below M)
  let Y : Draw J A := fun x _ =>
    miss (D.mark q.k) x * miss (D.mark q.i) x * miss (D.mark M) x - miss (D.mark q.k) x * R x
  have eq : (fun x s => miss (D.mark q.k) x *
      (miss (D.mark q.i) x * mutualHit (D:=D) M N d x s)) =
      (fun x s => ind (s M = d) * Y x s) := by
    funext x s
    by_cases hk : x (D.mark q.k) = 0
    · have slot : x (D.value M d) = x (D.mark q.i) := by rw [← e,map_add,hk,zero_add]
      by_cases hn : x (D.mark N) = 0 <;>
        simp only [mutualHit,Y,R,miss,slot,hk,hn,ind_and] <;>
        simp [ind,hn] <;> split_ifs <;> norm_num
    simp [Y,miss,ind,hk]
  rw [eq,coin_half D M d (f:=Y) (fun _ _ => rfl)]
  unfold Y
  rw [D.mean_ignore,D.E_sub]
  linarith only [pair,cost,bonus]

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.mutual_mass
