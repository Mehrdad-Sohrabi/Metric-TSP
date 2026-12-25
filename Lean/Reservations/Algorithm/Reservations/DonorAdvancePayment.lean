import Reservations.DonorAdvanceSelection
import Reservations.DonorAdvanceOpposite

/-! # §13. The revised complete-pair payments and the two directed rebates -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive
open Finset Parity Classical DonorTickets DonorGeometry SharedBits PartnerCharge
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

theorem ticket_zero (h : active Z j) (k : J) :
    ticket D (HighRebate.omitted Z) j k = 0 := by
  have off (x : Mask A) (s : J → Bool) : ¬HighRebate.omitted Z j k x s := by
    intro z
    obtain ⟨p,hp,yes⟩ := HighRebate.eligible z
    exact unchanged hp (fun g => yes.2.1 g.2.1) h
  simp [ticket,ticks,ind,off,D.mean_const]

theorem ordinary_ticket (Z : D.Family) (raw : J → ℕ) (j k : J) :
    ticket D (HighRebate.omitted Z) j k ≤ pay Z raw j k := by
  by_cases h : active Z j
  · rw [ticket_zero h]
    exact pay_nonneg raw h k
  rw [pay,dite_eq_right h]
  exact le_max_right ..

theorem after_ticket (Z : D.Family) (raw : J → ℕ) (j k : J) :
    adjusted Z (pay Z raw) j k ≤ adjusted Z (ticket D (HighRebate.omitted Z)) j k :=
  sub_le_sub_left (add_le_add (ordinary_ticket ..) (ordinary_ticket ..)) _

theorem carry (u : ¬active Z j) (v : ¬active Z k)
    (z : Due Z (HighRebate.cost Z raw) M j k i b) :
    Due Z (pay Z raw) (select Z M) j k i b := by
  simpa only [Due,adjusted,pay,quote,select,dite_eq_right u,
    dite_eq_right v] using z

include reg hh

theorem cover (a : Adj Z j k) :
    adjusted Z (pay Z raw) j k ≤ adjusted Z (ticket D (omitAt Z)) j k := by
  have step {j k} (h : Adj Z j k) : ticket D (omitAt Z) j k ≤ pay Z raw j k := by
    by_cases z : active Z j
    · rw [boost_zero reg hh h (witness z).hp (witness z).good]
      exact pay_nonneg raw z k
    rw [pay,dite_eq_right z]
    apply le_trans _ (le_max_left ..)
    apply le_trans _ (le_max_left ..)
    exact (le_add_of_nonneg_right (bonus_nn Z raw j k)).trans
      (le_add_of_nonneg_right (RSingle.taken_nn ..))
  exact sub_le_sub_left (add_le_add (step a) (step a.symm)) _

theorem regular_pair (w : SheetsRich Z raw M)
    (a : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
    (hp : Z j = .single p) (hq : Z k = .single q)
    (rp : D.Represented (row p)) (rq : D.Represented (row q))
    (t : q.i = i) (pick : Pick Z p (raw j)) :
    Due Z (HighRebate.cost Z raw) M j k i b ∧ Due Z (HighRebate.cost Z raw) M k j i b := by
  have transfer (x : funded Z raw M j k i b ∧ funded Z raw M k j i b) :
      Due Z (HighRebate.cost Z raw) M j k i b ∧ Due Z (HighRebate.cost Z raw) M k j i b :=
    ⟨(HighRebate.old ..).trans ((Turning.compared ..).trans x.1),
     (HighRebate.old ..).trans ((Turning.compared ..).trans x.2)⟩
  have E := edge reg hh a p q e
  have v : LocalMenus Z (changeAt Z raw) M := w.localMenus
  rcases lt_trichotomy (D.ht p.i) (D.height (D.mark p.k)) with lo|hi|hi
  · by_cases tw : twice D (row p)
    · exact transfer (doubles_paid reg hh a e hp hq t w.localMenus rp rq lo tw
        ((w p hp rp).doubleQ reg hh lo tw))
    exact transfer (paid_both hh a e (v.low_single reg hh a e hp hq rp rq t lo tw w.rateSingles))
  · by_cases ok : D.height (D.mark p.k) < D.ht i ∨ ¬twice D (row q)
    · have v := Turning.rich_prices reg hh a e hp hq t hi.symm ok w pick rp rq
      exact ⟨(HighRebate.old ..).trans v.1,(HighRebate.old ..).trans v.2⟩
    have n := not_or.mp ok
    obtain ⟨lo,_⟩ := below_if_high reg hh a e p q t hi.symm n.1
    exact HighRebate.both_prices reg hh a e hp hq rp t hi.symm w pick lo (not_not.mp n.2)
  apply transfer
  apply paid_both hh a e
  have z := (v.localData reg hh).complete_above reg hh
    (v.aligned reg hh) a e hp hq rp rq t hi
  change ticks D _ ≤ ((LocalMenus.picks (D:=D) M j k).side.port.weight
      (LocalMenus.picks (D:=D) M k j).side.port:ℝ) ∧
    ticks D _ ≤ ((LocalMenus.picks (D:=D) M k j).side.port.weight
      (LocalMenus.picks (D:=D) M j k).side.port:ℝ) at z
  simp only [LocalMenus.picks,E.label,E.flip.label] at z
  exact z

theorem pair {n : J → ℕ} (w : SheetsRich Z raw M) (v : LocalMenus Z n (select Z M))
    (a : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
    (hp : Z j = .single p) (hq : Z k = .single q)
    (rp : D.Represented (row p)) (rq : D.Represented (row q))
    (t : q.i = i) (pick : Pick Z p (raw j)) :
    Due Z (pay Z raw) (select Z M) j k i b ∧ Due Z (pay Z raw) (select Z M) k j i b := by
  have E := edge reg hh a p q e
  by_cases h : active Z j
  · obtain ⟨B,f,good,rel,m,_⟩ := changed (raw:=raw) (M:=M) hp h
    obtain ⟨u,y⟩ := complete reg hh good rel v a e hp hq rq t m
    exact ⟨(cover reg hh a).trans ((adjusted_upper hh a e _).trans u),
      (cover reg hh a.symm).trans ((adjusted_upper hh a.symm E.flip.slot _).trans y)⟩
  have d := unchanged hq (fun g => g.2.2 ⟨_,_,E.flip.lower hh t⟩)
  have z := regular_pair reg hh w a e hp hq rp rq t pick
  exact ⟨carry h d z.1,carry d h z.2⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.pair
