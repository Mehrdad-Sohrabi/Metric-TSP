import Reservations.DonorNextRegular

/-! # §13. The coincidence bit of a Q port opposite category 2 -/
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


/-- For a single representation this is exactly the class test X + J = H. -/
def coincidence (q : D.SinglePair k) : Prop :=
  ∃ B : RowPair D (row q), D.value q.i q.b + D.mark B.u = D.mark B.t

namespace Edge

variable (a : Edge p q i b) (same : p.i = i) (g : Joint.Frame p)

omit [Fintype J] in
theorem frame_partners (g : Joint.Frame p) (hh : D.Distinct) :
    partners p ↔ g.p.i = g.r.i := by
  constructor
  · rintro ⟨P,R,e,_⟩
    have h := (single_rep hh g.p P.earlier (P.pair.trans (add_comm _ _))).2.2.1
    have f := (single_rep hh g.r R.earlier (R.pair.trans (add_comm _ _))).2.2.1
    exact h.symm.trans (e.trans f)
  exact fun e => ⟨g.p,g.r,e,g.cPartners hh e⟩

include a same hh g
theorem q_slot : D.value q.i q.b = g.v := (a.lower hh same).symm.trans g.eq

theorem q_rep : row q = D.value g.r.k g.r.c + D.value g.r.i g.r.b :=
  (a.owner hh same).trans (g.r.pair.trans (add_comm _ _))

theorem q_not_twice : ¬twice D (row q) := by
  rw [a.owner hh same]
  rintro ⟨u,t⟩
  obtain ⟨m,c,c_lt,ec⟩ := t false
  obtain ⟨n,d,d_lt,ed⟩ := t true
  exact g.r.single ⟨u,m,n,false,c,d,c_lt,d_lt,ec,ed⟩

theorem q_low (reg : D.Regular) : low q := by
  have e := (value_inj hh (a.q_slot hh same g)).1
  unfold low
  rw [e,←a.same,←D.unique_top g.left (D.height_top reg (hh.nz p.k))]
  exact g.short

theorem frame_sum : D.value q.i q.b + D.mark g.r.k = g.c + g.z := by
  rw [g.same,a.q_slot hh same g,g.sum,add_comm g.v,add_assoc,double_zero,add_zero]

theorem tied : partners p ↔ coincidence q := by
  let W : RowPair D (row q) := ⟨g.r.k,g.r.i,g.r.c,g.r.b,g.r.earlier,a.q_rep hh same g⟩
  rw [frame_partners g hh]
  constructor
  · intro e
    refine ⟨W,?_⟩
    change D.value q.i q.b + D.mark g.r.k = D.mark g.r.i
    rw [a.frame_sum hh same g,←g.same_cz hh e]
    exact congrArg _ e
  rintro ⟨B,h⟩
  have f := B.unique_single hh (a.q_not_twice hh same g) W
  subst B
  change D.value q.i q.b + D.mark g.r.k = D.mark g.r.i at h
  rw [a.frame_sum hh same g] at h
  have eq : g.c = D.value g.r.i (!g.r.b) := by
    rw [← D.mark_partner,←h,add_comm _ (g.c+g.z),add_assoc]
    change g.c = g.c + (g.z + g.z)
    rw [double_zero,add_zero]
  exact (value_inj hh eq).1

omit g in
theorem cat2_test (reg : D.Regular) (two : category p = 2) :
    ¬twice D (row q) ∧ low q ∧ (partners p ↔ coincidence q) := by
  obtain ⟨_,rep,peer,tie⟩ := cat_two two
  obtain ⟨F,_,_⟩ := Joint.frame reg hh (D.chooseProfile hh) ⟨_,_,a.lower hh same⟩ tie rep peer
  exact ⟨a.q_not_twice hh same F,a.q_low hh same F reg,a.tied hh same F⟩
end Edge

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Edge.cat2_test
