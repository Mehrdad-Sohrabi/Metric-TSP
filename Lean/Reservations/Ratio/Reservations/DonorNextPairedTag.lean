import Reservations.DonorNextClass
import Reservations.TransferOnePairedLow

/-! # §13. Physical incidence descriptors for the paired records -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


namespace Paired

variable {c : Data} {s : Style} {n : ℕ} {v : Port} {M : J} {d : Bool}

theorem pair_angle (hh : D.Distinct) (tie : D.mark p.k + D.mark p.i = D.value M d) : M ≠ p.i := by
  intro h
  rw [h] at tie
  have t := cancel_right tie.symm
  rw [D.mark_partner] at t
  exact hh.sep _ _ _ t.symm

theorem available (a : visible p p.i (!p.b)) : incidence p := by
  obtain ⟨y,h⟩ := a
  refine ⟨y,?_⟩
  rw [←cancel_right h,p.pair,add_comm (D.value p.i p.b),add_assoc,D.partner,←D.mark_partner,add_assoc]
  simp only [←add_assoc,double_zero,add_zero]

theorem no_coin (reg : D.Regular) (hh : D.Distinct) (h : low p)
    (one : ¬twice D (row p)) (pair : paired p) : ¬coincidence p := by
  obtain ⟨M,d,tie⟩ := pair
  have above := h.trans_eq (OnePaired.low_top reg hh h tie).symm
  let R : RowPair D (row p) := ⟨M,p.i,d,!p.b,above,(Third.eq_pair p tie).trans (add_comm _ _)⟩
  rintro ⟨B,e⟩
  have eq := B.unique_single hh one R
  subst B
  change D.value p.i p.b + D.mark M = D.mark p.i at e
  have t := cancel_left e.symm
  rw [add_comm,D.mark_partner] at t
  exact hh.sep _ _ _ t.symm

variable (rep : D.Represented (row p)) (one : ¬twice D (row p))
    (pair : paired p) (code : Codes p c n)

include reg hh rep one pair code
theorem tag_of_sheet {i t : J} {b : Bool}
    (tag : rightTag c v (role p i t)
      (if t = i then true else if p.i = i then c.flag else false) b)
    (bit : t ≠ i → b = decide (D.ht i < D.ht t)) :
    Matches p i t v := by
  obtain ⟨roleEq,flag,dh,cat,r,off,lb,co,α⟩ := tag
  refine ⟨roleEq,?_,fun h => False.elim (Bool.false_ne_true (dh.symm.trans h)),cat.trans code.cat,
          ?_,off.trans code.off,fun ne => lb.trans (bit ne),?_,fun eq => α.trans (code.alpha eq)⟩
  · rwa [code.flag] at flag
  · rw [ite_eq_right one,r]
  intro zero _
  rw [decide_eq_false (no_coin reg hh ((cat_zero rep).mp zero) one pair),co]

theorem p_matches (t : D.mark p.k + D.mark p.i = D.value M d)
    (tag : rightTag c v .P c.flag (c.cat == 0)) : Matches p p.i M v := by
  have ne := pair_angle hh t
  apply tag_of_sheet reg hh rep one pair code (b:=c.cat == 0)
  · simpa [role,ne] using tag
  intro _
  rw [code.cat,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,cat_zero rep]
  rcases separated hh pair reg with lo|hi
  · exact iff_of_true lo (lo.trans_eq (OnePaired.low_top reg hh lo t).symm)
  exact iff_of_false (fun h => hi.not_gt h) (Third.below reg hh p hi t).not_gt

theorem d_matches (t : D.mark p.k + D.mark p.i = D.value M d)
    (tag : rightTag c v .D false (c.cat != 0)) : Matches p M p.i v := by
  have ne := pair_angle hh t
  apply tag_of_sheet reg hh rep one pair code (b:=c.cat != 0)
  · simpa [role,ne.symm] using tag
  intro _
  rw [code.cat,Bool.eq_iff_iff,bne_iff_ne,decide_eq_true_eq,Ne,cat_zero rep]
  rcases separated hh pair reg with lo|hi
  · exact iff_of_false (not_not.mpr lo) (lo.trans_eq (OnePaired.low_top reg hh lo t).symm).not_gt
  exact iff_of_true (fun h => hi.not_gt h) (Third.below reg hh p hi t)

theorem q_matches (y : J) (tag : rightTag c v .Q true false) :
    Matches p y y v := by
  apply tag_of_sheet reg hh rep one pair code (b:=false)
  · simpa [role] using tag
  exact fun ne => (ne rfl).elim

end Paired

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Paired.p_matches
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Paired.d_matches
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Paired.q_matches
