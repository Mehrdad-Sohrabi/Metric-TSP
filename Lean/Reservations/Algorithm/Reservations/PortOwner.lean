import Reservations.PortMenu

/-!
# §13. Covered complete-pair owners on the active upper event

For a positive residual and a complete-pair neighbor the strict test
can fail at a nonzero lower mark only if that neighbor's mark owner is
covered. This is the actual owner of the residual row.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.CompleteIncidence
open Finset Parity Classical FixedShares SharedBits LocalBits PartnerCharge DonorGeometry
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (eq : q.i = i) (opp : q.b = !b)

theorem seen (B : RowPair D (row p)) (once : ¬twice D (row p))
    (mark : row p = D.mark i) (zero : x (row p) = 0) (hh : D.Distinct)
    (cover : (Z i).protectedAt x s) :
    strictCover (x (D.value B.u B.a)) (x (D.mark B.u)) (x (D.mark B.t))
      (decide (s B.u = B.a)) (decide (s B.t = B.b)) = true := by
  cases h : Z i with
  | empty no => exact (no ⟨B.u,B.t,B.a,B.b,B.lt,mark.symm.trans B.eq⟩).elim
  | double d =>
    apply False.elim
    apply once
    refine ⟨d.i,fun c => ?_⟩
    obtain ⟨t,e,l,g⟩ := d.rep_any c
    exact ⟨t,e,l,mark.trans g⟩
  | single a =>
    let W : RowPair D (row p) :=
      ⟨a.k,a.i,a.c,a.b,a.earlier,mark.trans (a.pair.trans (add_comm _ _))⟩
    have bit : x (D.value a.i a.b) = x (D.value a.k a.c) := by
      rw [mark,a.pair,map_add] at zero
      exact add_right_cancel (zero.trans (double_zero _).symm)
    rw [B.unique_single hh once W,strictCover_iff]
    rw [h,Profile.protectedAt,cover_as_hundred,single_key] at cover
    unfold symbol at cover
    rw [bit] at cover
    exact cover

include reg hh adj hp hq eq opp
theorem active_forces (hit : live Z j k i b x s) (act : x (D.mark p.k) = 0)
    (low : x (D.mark p.i) ≠ 0) :
    x (D.value p.i p.b) = 0 ∧ (Z i).protectedAt x s := by
  have mark := owner reg hh adj hq eq opp p hit.2.1.2.2.1
  have slot := positive reg hh adj hq eq opp p hit act
  have up := slot.2.1
  rw [←D.mark_partner,map_add,act,add_zero] at up
  have bit := hit.2.1.1
  rw [p.pair,map_add,up,add_zero] at bit
  refine ⟨bit,?_⟩
  by_contra off
  have u : Paths.Uses D p.k j p.c := ⟨_,_,p.earlier,p.pair.trans (add_comm _ _)⟩
  have before : level D i < level D j := by
    rw [u.lvl reg hh]
    apply D.lower_top (D.height_top reg (hh.nz i))
    rw [←mark]
    exact rowLow p
  have v : D.PairEventAt x s j i p.k (!p.c) := by
    refine ⟨hit.2.1.1,hit.2.1.2.2.2.1,?_,slot⟩
    rw [←mark,slot_translated]
  apply hit.2.2.1
  refine .inr (.inr ⟨adj.facts.1.1,fun t => hit.2.2.1 (.inl t),.inr ?_⟩)
  exact ⟨i,_,_,before,v,off,.inl ⟨p,hp,low⟩⟩

theorem left_over (hit : remainder Z (omitAt Z) j k i b x s) (act : x (D.mark p.k) = 0)
    (diff : D.height (D.mark p.k) ≠ D.ht p.i) :
    x (D.mark p.i) ≠ 0 ∧ x (D.value p.i p.b) = 0 ∧ (Z i).protectedAt x s := by
  by_cases low : x (D.mark p.i) = 0
  · exact (hit.2.2 (.inl (.inl (.inr (opposite_paid reg hh adj hp hq eq opp hit.1 act low diff))))).elim
  exact ⟨low,active_forces reg hh adj hp hq eq opp hit.1 act low⟩

theorem low_paired_1024 (low : D.ht p.i < D.height (D.mark p.k)) (mate : paired p)
    (once : ¬ twice D (row p)) (e : D.mark j = D.mark k + D.value i b) :
    ticks D (remainder Z (omitAt Z) j k i b) ≤ 1024 := by
  apply le_trans _ (EmptyRow.inactive_limit reg hh adj e p.k)
  apply ticks_mono
  intro x s hit
  refine ⟨hit.1,fun act => ?_⟩
  obtain ⟨off,bits,cv⟩ := left_over reg hh adj hp hq eq opp hit act low.ne'
  obtain ⟨M,d,g⟩ := mate
  have top := OnePaired.low_top reg hh low g
  let B : RowPair D (row p) :=
    ⟨M,p.i,d,!p.b,low.trans_eq top.symm,(Third.eq_pair p g).trans (add_comm _ _)⟩
  have mark := owner reg hh adj hq eq opp p e
  have zero : x (row p) = 0 := by rw [mark];exact hit.1.2.1.2.2.2.1
  have rowB : x (D.value M d) = x (D.mark p.i) := by rw [←g,map_add,act,zero_add]
  have c := seen B once mark zero hh cv
  simp [strictCover,B,rowB,off] at c

end Reservations.Selection.System.Transfer.CompleteIncidence
#print axioms Reservations.Selection.System.Transfer.CompleteIncidence.low_paired_1024
