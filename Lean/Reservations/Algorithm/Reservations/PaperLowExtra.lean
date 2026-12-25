import Reservations.PaperLowWitness

/-!
# The two disjoint C payments

Use the fresh upper orientation on C=J=0 and also when C=1,
J=h_w=0. Outside the two anomalous forms, their combined mask
mass is sufficient for the original alpha of 112.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowPanel
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}
    (S : LowPanel q) {p : D.SinglePair q.k}

def bothMasks (p : D.SinglePair q.k) (x : Mask A) :=
  (1/2) * (ind (S.hit 0 x) + ind (S.extra p x))

theorem both_read (pk : p.k = S.k) : D.Earlier (D.ht S.k) (S.bothMasks p) := by
  have wt := p.earlier
  rw [pk] at wt
  intro n hn x
  simp only [bothMasks,S.read_hit 0 n hn x,extra,LinearMap.add_apply,
    D.mark_lower S.k n hn,D.mark_lower p.i n (wt.le.trans hn),
    (D.top S.t S.e).1 n (S.tk.trans_le hn),add_zero]

theorem both_offer (w : OwnerPlan Z) (hp : Z q.k = .single p)
    (pk : p.k = S.k) (code : (Profile.single p).code = .l100) :
    Offers w q S.k 55 (S.bothMasks p) := by
  intro x s a
  unfold bothMasks
  by_cases ex : S.extra p x
  · have off : ¬S.hit 0 x := fun h => zero_ne_one (h.1.symm.trans ex.1)
    rw [ind_zeroP off,zero_add,ind_oneP ex,show (2:ℝ)*(1/2*1)=1 by norm_num]
    have z := (symbol_five.mp ((key55_iff q x s).mp a).2).2.1
    exact S.upper_pair w hp pk code (.inl rfl) a ex.2.1 (.inr ⟨z,ex.2.2⟩)
  rw [ind_zeroP ex,add_zero]
  exact S.offer_hit w hp pk code (.inl ⟨rfl,rfl⟩) x s a

theorem both_mass (reg : D.Regular) (hh : D.Distinct) (ne : ¬S.exceptional)
    (pk : p.k = S.k) (pc : p.c = !S.d) (ok : ¬S.anomaly p) :
    3/64 ≤ D.E 0 (fun x => lowMask q 0 x * S.bothMasks p x) := by
  have e (x : Mask A) : lowMask q 0 x * S.bothMasks p x =
    1/2 * (lowMask q 0 x * ind (S.hit 0 x) + lowMask q 0 x * ind (S.extra p x)) := by
    rw [bothMasks]
    ring
  rw [funext e,D.E_mul,D.E_add,S.hit_mass reg hh ne]
  linarith only [S.extra_mass reg hh ne pk pc ok]

theorem both_C (reg : D.Regular) (hh : D.Distinct)
    (w : OwnerPlan Z) (ne : ¬S.exceptional) (hpc : ¬D.pairedChild j)
    (one : number (Z q.i).code = 100)
    (hp : Z q.k = .single p) (pk : p.k = S.k) (pc : p.c = !S.d)
    (code : (Profile.single p).code = .l100) (ok : ¬S.anomaly p)
    (hα : (w.numbers j).α ≤ 112) (b C : Bool) : cSide w q b C := by
  have nn (x : Mask A) : 0 ≤ S.bothMasks p x :=
    mul_nonneg (by norm_num) (add_nonneg (ind_nonneg _) (ind_nonneg _))
  exact S.C_price reg hh w hpc one _ nn (S.both_read pk) (S.both_offer w hp pk code)
    (S.both_mass reg hh ne pk pc ok) (by linarith) b C

end Reservations.Selection.System.Transfer.LowPanel
