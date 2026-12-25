import Reservations.ZeroNextShifted

/-!
# §13. Saving a prescribed triple at an exceptional incidence

The orientations at the marked top are paired. If an active arm is
available on a given singleton plane, at most one of those orientations
can be uncovered. The mask probability is therefore credited even when
the singleton orientation also appears in that arm.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {p q d : Bool}


def availableOn (i : J) (d : Bool) (B : Arm D j M p) (x : Mask A) :=
  x (D.mark j) = 0 ∧ x (D.value i d) = 0 ∧ x (D.mark i) = 0 ∧ ticketMask B x

theorem quiet_off_ticket (top : D.Top (D.ht M) (D.mark j)) (B : Arm D j M p)
    (x : Mask A) (ok : ticketMask B x) : ¬full D j x := by
  intro h
  have hx : x (remRow D j M true) = 0 := ((full_equiv top x).mp h).2.1
  apply ok.2.2.2
  by_cases e : p = true
  · exact e.symm ▸ hx
  rw [bool_neP e,←rem_flip,map_add,ok.1,hx,add_zero]

theorem triple_credit (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (low : D.ht i < D.ht M)
    (B : Arm D j M p) (k : J) (d : Bool) :
    upperCost D j k i d + 16 * D.E 0 (fun x => ind (availableOn i d B x)) ≤ 3 := by
  let f := fun x s => ind (uncovered D j k i d x s)
  let g := fun x => ind (availableOn i d B x)
  let base := fun x s => miss (D.mark j) x * quiet D j i d x s
  have charges (x : Mask A) (s : J → Bool) :
      f x s + f x (flip M s) + g x * ind (s i = d) ≤ 2 * base x s := by
    have ok (t : J → Bool) (e : uncovered D j k i d x t) (st : t i = s i) :
        base x s = 1 := by
      have pc := e.1.2.2.2
      unfold PositiveC at pc
      rw [st] at pc
      unfold base
      rw [miss,ind_oneP e.1.1,one_mul,quiet]
      exact ind_oneP ⟨fun a => e.2 (.inl a),pc⟩
    by_cases r : availableOn i d B x ∧ s i = d
    · have eq : base x s = 1 := by
        unfold base
        rw [miss,ind_oneP r.1.1,one_mul,quiet]
        exact ind_oneP ⟨quiet_off_ticket top B x r.1.2.2.2,r.1.2.2.1,r.1.2.1,r.2⟩
      unfold g f
      rw [eq,ind_oneP r.1,ind_oneP r.2]
      by_cases hit : uncovered D j k i d x s
      · have lt := arm_lt top B
        have no : ¬uncovered D j k i d x (flip M s) := fun h =>
          not_pair hit h r.1.2.2.2.1 (ht_ne lt).symm (ht_ne (B.lt.trans lt)).symm
            (ht_ne B.lt).symm B.eq ⟨r.1.2.2.2.2.1,r.1.2.2.2.2.2.1⟩
        rw [ind_oneP hit,ind_zeroP no]
        norm_num
      rw [ind_zeroP hit]
      linarith only [ind_le_one (uncovered D j k i d x (flip M s))]
    unfold g f
    rw [←ind_and,ind_zeroP r,add_zero]
    by_cases l : uncovered D j k i d x s
    · rw [ok s l rfl,ind_oneP l]
      linarith only [ind_le_one (uncovered D j k i d x (flip M s))]
    rw [ind_zeroP l,zero_add]
    by_cases l' : uncovered D j k i d x (flip M s)
    · rw [ok _ l' (by simp [flip,ht_ne low]),ind_oneP l'];norm_num
    rw [ind_zeroP l']
    exact mul_nonneg (by norm_num) (mul_nonneg (miss_bounds _ _).1 (ind_nonneg _))
  have both := D.mean_mono charges
  rw [D.mean_add,D.mean_add,D.mean_flip M f,D.coin_half i g d,D.mean_mul] at both
  have lo := low.trans (D.lower_top top (D.mark_lower j))
  have h := quiet_mass reg hh top lo d true true
  have test : D.Readable (D.ht j) (quiet D j i d) :=
    (((full_at reg hh (top_le reg hh j)).comp Not).comp₂ (readable_positive lo d) And).comp ind
  rw [stage_charge (early_of_readable test)] at h
  change 2 * D.mean base ≤ 3/32 at h
  change 64 * D.mean f + 16 * D.E 0 g ≤ 3
  linarith only [h,both]

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.triple_credit
