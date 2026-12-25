import Reservations.PaperZeroSeparateMark
import Reservations.TransferSeparateOffer

/-!
# Distinct-top pairs with type-zero lower donor

At an unmarked top a ticket away from w succeeds with mass 1/16
on the extra event. If all tickets use w, a single-owner cap gives
the interpolation floor directly. At a marked top either the missing
upper sign is covered by the full lower regime, or the two lower
equations pass on an additional one eighth of the panel.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Separate
open Finset Parity LocalBits Signed Signed.Table Classical Joint
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family} {P : OwnerPlan Z} {a : Tickets D}

namespace Frame
variable (g : Frame q) (U : Window q)

include U in
theorem only_ticket (ht : TicketNeed P a) (un : unmarked D g.L)
    (only : ∀ r ∈ a.picks g.L, r.1 = g.p.i) (C : Bool) :
    D.stageMean g.L g.l C false (P.zeroNeed g.L) ≤ 1/4 := by
  by_cases live : (a.picks g.L).Nonempty
  · obtain ⟨r,hr⟩ := live
    have low := (a.below _ un _ hr).trans (top_le U.reg U.hh _)
    rw [only r hr] at low
    exact unique_ticket_cap U.reg U.hh ht un g.l C low only
  have nil : a.picks g.L = ∅ := not_nonempty_iff_eq_empty.mp live
  rw [ticket_stage U.reg U.hh ht un]
  norm_num [chargeMean,Tickets.demand,nil,ind,D.mean_const]

theorem unmarked_bound (gd : Good g P) (ht : TicketNeed P a)
    (un : unmarked D g.L) (no : ¬D.Represented (D.mark g.L)) :
    1/2 ≤ U.mu (original q P) := by
  by_cases only : ∀ r ∈ a.picks g.L, r.1 = g.p.i
  · have pay (x : Mask A) (s : J → Bool) (t : Bool)
        (on : ((Profile.single q).item x s).key = U.key) (_ : x g.w ≠ 0) :
        1/3 ≤ P.src j g.L g.l x (writeBit g.p.k g.p.c t s) := by
      obtain ⟨_,_,al,nl⟩ := g.sides_active U on
      have h := ticket_price U.reg U.hh gd.readable ht un g.l g.belowL al
        (s:=writeBit g.p.k g.p.c t s) (by rw [readOther (g.diff U.hh).symm];exact nl)
        (1/4) (g.only_ticket U ht un only) (by norm_num)
      linarith only [h.1]
    have step := g.lower_offer U gd no (fun _ _ => 1/3) pay
    simp only [mul_comm _ ((1:ℝ)/3),U.times,g.positive_mass U] at step
    linarith only [step]
  push Not at only
  obtain ⟨⟨t,b⟩,mem,other⟩ := only
  have low : D.ht t < level D g.L := a.below g.L un _ mem
  have tm : t ≠ g.p.k := (D.ht_ne (low.trans g.low)).symm
  let Y : Draw J A := fun x s => ind (D.PositiveC x s t b)
  have pay (x : Mask A) (s : J → Bool) (u : Bool)
      (on : ((Profile.single q).item x s).key = U.key) (_ : x g.w ≠ 0) :
      Y x s ≤ P.src j g.L g.l x (writeBit g.p.k g.p.c u s) := by
    obtain ⟨_,_,al,nl⟩ := g.sides_active U on
    by_cases y : D.PositiveC x s t b
    · have hit : D.PositiveC x (writeBit g.p.k g.p.c u s) t b := by
        simpa only [PositiveC,readOther tm] using y
      refine (ind_le_one _).trans ?_
      have h := zero_le_src U.reg U.hh gd.readable g.l g.belowL (no_code no) al
        (s:=writeBit g.p.k g.p.c u s) (by rw [readOther (g.diff U.hh).symm];exact nl)
      refine le_trans ?_ h
      rw [ht _ un,Tickets.demand]
      exact (ind_oneP (show x (D.mark g.L) = 0 ∧ ∃ r ∈ a.picks g.L,
        D.PositiveC x (writeBit g.p.k g.p.c u s) r.1 r.2 from ⟨al,⟨t,b⟩,mem,hit⟩)).ge
    exact (ind_zeroP y).le.trans (P.src_range _ _ _ _ _).1
  have step := g.lower_offer U gd no Y pay
  unfold Y at step
  rw [g.ticket_positive U low other b] at step
  linarith only [step]

end Frame

theorem unrepresented (g : Frame q) (U : Window q) (gd : Good g P)
    (hfr : FullRegimeNeed P) (_ha : AssignedSingletons P) (ht : TicketNeed P a)
    (no : ¬D.Represented (D.mark g.L)) : 1/2 ≤ U.mu (original q P) := by
  by_cases eq : D.ht g.p.i = level D g.L
  · exact g.at_top U gd no hfr eq
  by_cases un : unmarked D g.L
  · exact g.unmarked_bound U gd ht un no
  unfold unmarked at un
  push Not at un
  obtain ⟨M,m⟩ := un
  have step := g.lower_offer U gd no
    (fun x _ => ind (x (g.lowerRow M true) = 0 ∧ x (D.mark M) = 0))
    (fun x s t on _ => g.marked_offer U gd hfr no m x s t on)
  rw [g.marked_mass U no m eq] at step
  linarith only [step]

end Reservations.Selection.System.Transfer.Separate
#print axioms Reservations.Selection.System.Transfer.Separate.unrepresented
