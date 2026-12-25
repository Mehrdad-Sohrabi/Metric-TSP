import Reservations.DonorNextTag

/-! # §13. Compatibility of independently decoded physical incidences -/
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


variable {v u : Port}

namespace Edge
variable (a : Edge p q i b) (h : Matches p i q.i v) (g : Matches q i p.i u)

include a h g
theorem flagP (hh : D.Distinct) (same : p.i = i) (rep : D.Represented (row q)) :
    v.role = .P ∧ u.role = .Q ∧ v.represented = u.represented := by
  obtain ⟨vp,rf⟩ := h.atP same (a.p_exclusive hh same)
  obtain ⟨uq,rg⟩ := g.atQ same
  rw [a.owner hh same] at rep
  exact ⟨vp,uq, by rw [rf,rg,decide_eq_true rep]⟩

theorem matchPQ (reg : D.Regular) (hh : D.Distinct) (same : p.i = i)
    (hp : D.Represented (row p)) (hq : D.Represented (row q)) : v.PQ u = true := by
  have tie (two : v.cat = 2) :
      u.reps = 1 ∧ u.cat = 0 ∧ (v.alpha == 160) = u.coincidence := by
    rw [h.cat] at two
    obtain ⟨one,lo,eq⟩ := a.cat2_test hh same reg two
    have c := (cat_zero hq).mpr lo
    refine ⟨by rw [g.reps,ite_eq_right one],g.cat.trans c,?_⟩
    rw [g.coin c one,h.alpha two,eq]
    split
    next yes => rw [decide_eq_true yes];rfl
    next no => rw [decide_eq_false no];rfl
  have z (zero : v.cat = 0) : u.cat = 5 := by
    rw [h.cat,cat_zero hp] at zero
    exact g.cat.trans ((cat_five hq).mpr (a.p_low reg hh same zero))
  simp only [Port.PQ,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  refine ⟨?_,?_⟩
  · by_cases two : v.cat = 2
    · obtain ⟨u₁,u₂,x⟩ := tie two
      exact .inr ⟨⟨u₁,u₂⟩,x⟩
    exact .inl two
  by_cases zero : v.cat = 0
  · exact .inr (z zero)
  exact .inl (.inl zero)

theorem compatible (reg : D.Regular) (hh : D.Distinct)
    (hp : D.Represented (row p)) (hq : D.Represented (row q)) :
    v.compatible u = true := by
  unfold Port.compatible
  rw [a.priority h g reg hh,Bool.and_true]
  by_cases left : p.i = i
  · obtain ⟨vp,uq,r⟩ := a.flagP h g hh left hq
    rw [r,beq_self_eq_true,Bool.true_and,vp,uq]
    exact a.matchPQ h g reg hh left hp hq
  by_cases right : q.i = i
  · obtain ⟨up,vq,r⟩ := a.flip.flagP g h hh right hp
    rw [r,beq_self_eq_true,Bool.true_and,up,vq]
    exact a.flip.matchPQ g h reg hh right hq hp
  by_cases same : p.i = q.i
  · obtain ⟨vd,rv⟩ := h.d same right
    obtain ⟨ud,ru⟩ := g.d same.symm left
    rw [vd,rv,ud,ru]
    change (true && ((v.cat == u.cat) && (v.offset == u.offset))) = true
    rw [a.d_cat h g same hp hq,a.d_off h g reg hh same,beq_self_eq_true,beq_self_eq_true]
    rfl
  have o : Ordinary p q i := ⟨left,right,same⟩
  obtain ⟨vr,rv⟩ := h.r o
  obtain ⟨ur,ru⟩ := g.r o.flip
  rw [vr,ur,rv,ru]
  change (true && (v.oneR u && u.oneR v)) = true
  rw [a.r_test h g reg hh o hp hq,a.flip.r_test g h reg hh o.flip hq hp]
  rfl
end Edge

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Edge.compatible
