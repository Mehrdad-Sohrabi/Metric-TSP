import Reservations.DonorAdvanceSkyChoice

/-! # §13. The high reservations fit the same primary budgets -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Higher
open Finset Parity Classical LocalBits DonorTickets DonorGeometry SharedBits PartnerCharge UpperPanel
open Cover.CycleTree (Represents)
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k l i : J} {b : Bool} {Z : D.Family}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    {P : ResidualPair D (row q)} {t : Option Shape} {raw : J → ℕ} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

theorem ordinary_nn (h : active Z k) (raw : J → ℕ) (j : J) : 0 ≤ cost Z raw k j := by
  rw [cost,dite_eq_left h]
  apply mul_nonneg (by norm_num : (0:ℝ) ≤ 32768)
  rw [←D.mean_const 0]
  exact D.mean_mono fun _ _ => ind_nonneg _

include reg hh
theorem no_prior (a : Adj Z k j) (hq : Z k = .single q) (g : Sky.Good q) :
    ticket D (omitAt Z) k j = 0 := by
  have hi : D.height (D.mark q.k) = D.ht q.i := g.1
  have off (x : Mask A) (s : J → Bool) : ¬omitAt Z k j x s := by
    rintro (((u|u)|u)|u)
    · exact hi.not_lt (EmptyRow.receiving reg hh a q
        (u.resolve_left (EmptyRow.ineligible hq g.2.1.repr))).2.2
    · exact EmptyRow.not_active hq (fun h => hi.not_lt h.1) u
    · exact hi.not_lt (Switched.facts hq u).2.1
    exact not_low g (debit_info a hq u).1.1
  simp [ticket,ticks,ind,off,D.mean_const]

theorem old_zero (a : Adj Z k j) (hq : Z k = .single q) (g : Sky.Good q) :
    Adaptive.Model.cost Z raw k j = 0 := by
  have off : ¬Boost q := fun h => not_low g h.1
  have bad : ¬RSingle.Eligible q := fun h => h.2.1 g.2.1
  have no : ¬Receives Z k j := by
    rintro ⟨q',hq',u,_⟩
    obtain rfl := Profile.single.inj (hq.symm.trans hq')
    exact off u
  have none : ¬Adaptive.MatePay.target Z k j := by
    rintro ⟨q',hq',u,_⟩
    obtain rfl := Profile.single.inj (hq.symm.trans hq')
    exact not_low g u.1
  have nil : ticket D (HighRebate.omitted Z) k j = 0 := by
    have y (x : Mask A) (s : J → Bool) : ¬HighRebate.omitted Z k j x s := by
      intro u
      obtain ⟨v,hv,yes⟩ := HighRebate.eligible u
      obtain rfl := Profile.single.inj (hq.symm.trans hv)
      exact bad yes
    simp [ticket,ticks,ind,y,D.mean_const]
  rw [Adaptive.Model.cost,dite_eq_right (Adaptive.Model.absent hq off),
    Adaptive.MatePay.cost,ite_eq_right none,Adaptive.pay,dite_eq_right (Adaptive.unchanged hq off),
    HighRebate.cost,Turning.original hq (fun h => h.2 g.2.1),RSingle.paid,RSingle.none hq bad,
    add_zero,credits,bonus,ite_eq_right no,add_zero,nil,no_prior reg hh a hq g,max_self]

theorem more (a : Adj Z k j) : Adaptive.Model.cost Z raw k j ≤ cost Z raw k j := by
  by_cases h : active Z k
  · rw [old_zero reg hh a (entry h).hz (entry h).good]
    exact ordinary_nn h _ _
  rw [cost,dite_eq_right h]

theorem after (a : Adj Z k j) :
    adjusted Z (cost Z raw) k j ≤ adjusted Z (Adaptive.Model.cost Z raw) k j :=
  sub_le_sub_left (add_le_add (more reg hh a) (more reg hh a.symm)) _

theorem cover (a : Adj Z k j) :
    adjusted Z (cost Z raw) k j ≤ adjusted Z (ticket D (omitAt Z)) k j :=
  (after reg hh a).trans (Adaptive.Model.cover reg hh a)

theorem rebate (a : Adj Z k j) (hq : Z k = .single q) (no : ¬Boost q) :
    HighRebate.cost Z raw k j ≤ cost Z raw k j := by
  apply le_trans _ (more reg hh a)
  rw [Adaptive.Model.cost,dite_eq_right (Adaptive.Model.absent hq no)]
  apply le_trans _ (Adaptive.MatePay.more ..)
  rw [Adaptive.pay,dite_eq_right (Adaptive.unchanged hq no)]

variable [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
include hg in
theorem splits (rest : D.ChildRestriction) (pre : PrimaryRecords Z raw)
    (ma : Adaptive.Model.matched Z raw) (mb : matched Z raw) :
    Splits Z (Isolated.revise Z (Adaptive.Model.count Z raw)) (cost Z raw) := by
  have base := Adaptive.Model.splits reg hh hg pre ma
  constructor
  · intro k j a
    exact (base.nn a).trans (more reg hh a)
  · intro k j a
    by_cases h : active Z k
    · let T := entry h
      obtain ⟨_,_,off⟩ := single_of_code (Z:=Z) a.facts.1.1
      rw [cost,dite_eq_left h,surplus,ite_eq_left a.actual_path,local_single _ T.q T.hz,
        revised reg hh T.hz T.good,mb k h]
      exact (le_sub_iff_add_le'.mpr (Sky.one reg hh T.good T.fit rest T.hz off
        (singletonRow D k j))).trans (le_max_right ..)
    rw [cost,dite_eq_right h]
    exact base.one a
  intro k j l a c ne
  by_cases h : active Z k
  · let T := entry h
    obtain ⟨_,_,off⟩ := single_of_code (Z:=Z) a.facts.1.1
    rw [cost,cost,dite_eq_left h,dite_eq_left h,surplus,ite_eq_left a.actual_path,
      local_single _ T.q T.hz,revised reg hh T.hz T.good,mb k h]
    exact (le_sub_iff_add_le'.mpr (Sky.two reg hh T.good T.fit rest T.hz off hg a c ne)).trans
      (le_max_right ..)
  rw [cost,cost,dite_eq_right h,dite_eq_right h]
  exact base.two a c ne

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Higher
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Higher.splits
