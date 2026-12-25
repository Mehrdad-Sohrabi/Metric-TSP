import Reservations.TransferSeparateFourier

/-!
# Vanishing characters of the lower mask and its translates
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Separate
open Finset Parity LocalBits Signed Signed.Table Classical Joint
set_option maxHeartbeats 1750000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j i k M : J} {q : D.SinglePair j} {a : A}

variable [Fintype J]
namespace Frame
variable (g : Frame q) (U : Window q)

theorem low_mark : D.Below (D.ht g.p.k) g.T :=
  fun _ h => D.mark_lower _ _ (g.p.earlier.le.trans h)
theorem low_slot (b : Bool) : D.Below (D.ht g.p.k) (D.value g.p.i b) :=
  fun _ h => (D.top _ _).1 _ (g.p.earlier.trans_le h)

theorem zeroMark : U.coeff g.T = 0 :=
  g.unbiased U g.low_mark (fun _ d => U.hh.sep _ _ d) (U.hh.nz _) (fun e => g.other U.hh (U.hh.inj e))

theorem zeroSlot (b : Bool) : U.coeff (D.value g.p.i b) = 0 := by
  refine g.unbiased U (g.low_slot b) (fun _ _ h => g.otherI U.hh (D.slot_unique U.hh h).1) ?_
    (fun e => U.hh.sep _ _ _ e.symm)
  intro h
  have e := (D.top g.p.i b).2
  rw [h,map_zero] at e
  exact zero_ne_one e

theorem zeroW : U.coeff g.w = 0 := g.zeroSlot U _
theorem zeroWT : U.coeff (g.w+g.T) = 0 := by
  rw [w,T,D.mark_partner];exact g.zeroSlot U _

theorem lowerZero (low : D.Below (level D g.L) a) (nz : a ≠ 0) :
    U.coeff a = 0 := by
  have lowI := g.belowI U.reg U.hh
  refine g.unbiased U (fun _ h => low _ (g.low.le.trans h)) ?_ nz ?_
  · intro _ b h
    have t := low _ lowI.le
    rw [h,(D.top _ _).2] at t
    exact one_ne_zero t
  intro h
  have t := low _ le_rfl
  unfold level at t
  rw [h,(D.height_top U.reg (U.hh.nz _)).2] at t
  exact one_ne_zero t

theorem extra (b : Bool) (low : D.Below (level D g.L) a) :
    U.coeff (D.value g.p.i b + a) =
      D.coeff 0 (D.value g.p.i b + a) + D.coeff 0 (D.mark g.L + (D.value g.p.i b + a)) := by
  refine g.characterize U (D.below_add (g.low_slot _) (fun _ h => low _ (g.low.le.trans h))) ?_
  intro _ d e
  have ev := top_add_below (D.top q.i d) (show D.Below (D.ht q.i) a from
    fun _ h => low _ ((g.belowI U.reg U.hh).le.trans h))
  rw [cancel_right e.symm] at ev
  exact g.otherI U.hh (D.inj (D.unique_top (D.top _ _) ev))

theorem extraPos (b : Bool) (low : D.Below (level D g.L) a) :
    0 ≤ U.coeff (D.value g.p.i b + a) := by
  have e : D.Below D.n (D.value g.p.i b + a) :=
    D.below_add (D.value_below _ _) (fun _ h => low _
      ((g.low.trans (D.bound _)).le.trans h))
  rw [g.extra U b low]
  exact add_nonneg (positive_coeff U.reg e) (positive_coeff U.reg (D.below_add (D.mark_below _) e))

theorem addW (low : D.Below (level D g.L) a) : 0 ≤ U.coeff (g.w+a) :=
  g.extraPos U _ low
theorem addWT (low : D.Below (level D g.L) a) : 0 ≤ U.coeff (g.w+g.T+a) := by
  rw [w,T,D.mark_partner];exact g.extraPos U _ low

theorem extraZero (low : D.Below (level D g.L) a) (nw : a ≠ g.w) (nm : a ≠ D.mark g.p.k) :
    U.coeff (g.w+a) = 0 := by
  have ba : D.Below D.n (g.w+a) :=
    D.below_add (D.value_below _ _) (fun _ h => low _ ((g.low.trans (D.bound _)).le.trans h))
  have nz : g.w+a ≠ 0 := fun h => nw (add_left_cancel (h.trans (double_zero _).symm))
  have nr : D.mark g.L + (g.w+a) ≠ 0 := by
    rw [← add_assoc,add_comm _ g.w,g.identity]
    exact fun h => nm (add_left_cancel (h.trans (double_zero _).symm))
  unfold w at ba nz nr
  change U.coeff (D.value g.p.i g.p.b + a) = _
  rw [g.extra U _ low,D.fair_nonzero U.reg.complete ba nz,
    D.fair_nonzero U.reg.complete (D.below_add (D.mark_below _) ba) nr,add_zero]

theorem addMark {k : J} (h : D.ht k ≤ level D g.L) :
    U.coeff (g.w+D.mark k) = 0 := by
  refine g.extraZero U (fun _ t => D.mark_lower _ _ (h.trans t)) (U.hh.sep _ _ _) ?_
  exact fun e => (h.trans_lt g.low).ne (congrArg D.ht (U.hh.inj e))

theorem addSlot {k : J} {b : Bool} (h : D.ht k < level D g.L)
    (hit : ∃ i d, D.mark g.L = D.value k b + D.value i d) :
    U.coeff (g.w+D.value k b) = 0 := by
  refine g.extraZero U (fun _ t => (D.top _ _).1 _ (h.trans_le t)) ?_
    (fun e => U.hh.sep _ _ _ e.symm)
  intro e
  obtain ⟨i,d,hi⟩ := hit
  rw [e] at hi
  exact U.hh.sep _ _ _ (g.identity.symm.trans (by rw [hi,← add_assoc,double_zero,zero_add]))

end Frame

end Reservations.Selection.System.Transfer.Separate

#print axioms Reservations.Selection.System.Transfer.Separate.Frame.addSlot
