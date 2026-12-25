import Reservations.DonorOtherP

/-!
# §13, a direct 1024 bound at high Q

This argument works on the physical event. At a zero common upper
mark and nonzero lower mark the owner of the residual has symbol 2
at its upper slot. Thus it is uncovered and the locked strict test
applies. If both marks vanish the opposite active triple is charged
to the other endpoint. Homogeneous halving handles the rest.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.CompleteIncidence
open Finset Parity Classical FixedShares DonorGeometry SharedBits LocalBits
set_option maxHeartbeats 3400000
set_option maxRecDepth 14500
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k)
    (hp : Z j = .single p) (hq : Z k = .single q)
    (eq : q.i = i) (opp : q.b = !b)
    (hi : D.height (D.mark p.k) < D.ht p.i)
    (rep : D.Represented (row p))

theorem two_off : ∀ a h : F, ∀ s : Bool,
    ¬protectedPair 100 (10 * digit a h s + 2) := by
  unfold protectedPair
  decide +kernel

include reg hh hi rep
theorem unprotected (mark : row p = D.mark i) (bit : x (D.value p.i p.b) = 0)
    (low : x (D.mark p.i) ≠ 0) : ¬(Z i).protectedAt x s := by
  obtain ⟨M,d,e⟩ := high_paired p reg hh hi rep
  have lt := Third.below reg hh p hi e
  have eqp := mark.symm.trans (Third.eq_pair p e)
  have top := D.repr_top _ _ lt eqp
  have off : D.Nonslot (D.mark i + D.value p.i p.b) := by
    rw [←mark,row,add_assoc,double_zero,add_zero]
    exact hh.sep _
  cases hz : Z i with
  | empty no => exact (no (mark ▸ rep)).elim
  | double P =>
    obtain ⟨r,_⟩ := single_partner top (mark ▸ rep) off
    exact (r.single ⟨P.i,P.k,P.l,P.d,P.b,P.c,P.lt,P.lt',P.left,P.right⟩).elim
  | single r =>
    obtain ⟨same,up,_⟩ := single_rep hh r lt eqp
    have on : x (D.mark p.i) = 1 := (binary _).resolve_left low
    have a : D.symbol x s r.k r.c = 2 := by
      rw [←same,←up,symbol,←D.mark_partner,map_add,bit,on,zero_add]
      simp [digit]
    rw [Profile.protectedAt,cover_as_hundred,single_key,a]
    unfold symbol
    exact two_off _ _ _

include adj hp hq eq opp
theorem high_forced (hit : live Z j k i b x s) (act : x (D.mark p.k) = 0)
    (low : x (D.mark p.i) ≠ 0) : False := by
  have mark := owner reg hh adj hq eq opp p hit.2.1.2.2.1
  have slot := positive reg hh adj hq eq opp p hit act
  have up := slot.2.1
  rw [←D.mark_partner,map_add,act,add_zero] at up
  have bit := hit.2.1.1
  rw [p.pair,map_add,up,add_zero] at bit
  have off := unprotected (Z:=Z) (s:=s) reg hh hi rep mark bit low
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

theorem high_1024 (e : D.mark j = D.mark k + D.value i b) :
    ticks D (remainder Z (EmptyRow.relief Z) j k i b) ≤ 1024 := by
  apply le_trans _ (EmptyRow.inactive_limit reg hh adj e p.k)
  apply ticks_mono
  intro x s hit
  refine ⟨hit.1,fun act => ?_⟩
  by_cases low : x (D.mark p.i) = 0
  · exact hit.2.2 (.inr (opposite_paid reg hh adj hp hq eq opp hit.1 act low hi.ne))
  exact high_forced reg hh adj hp hq eq opp hi rep hit.1 act low

end Reservations.Selection.System.Transfer.CompleteIncidence
#print axioms Reservations.Selection.System.Transfer.CompleteIncidence.high_1024
