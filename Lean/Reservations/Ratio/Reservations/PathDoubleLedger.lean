import Reservations.PathDoubleEnds

/-!
# Two strings, unused allowances at the skipped end

The ordinary end of the omission is a leaf. It supplies no test, so
one missing incidence and the increment for the omitted edge remain
available in the common debit. The two grouped entries carry their
actual surcharge and their own incidence.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.OrientedBlock
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T : Labels q.final.card}
  {e : Label q.final.card} {U : Piece n}

def trialCost (b : q.OrientedBlock J H T) := ∑ e ∈ H \ b.groupEdges, (1-q.cap e)
def groupRise (b : q.OrientedBlock J H T) := ∑ e ∈ b.groupEdges, surcharge x (b.dirs.peer e)
def groupCost (b : q.OrientedBlock J H T) := ∑ e ∈ b.groupEdges, (1-q.cap e)

namespace Single
variable {b : q.OrientedBlock J H T} (s : b.Single)

theorem absent : s.v ∉ b.dirs.held s.o := by
  intro h
  obtain ⟨e,he,hu,hv⟩ := b.dirs.held_mem.mp h
  have eq : e = s.p := Sym2.map.injective q.U_inj (by rw [b.dirs.actual e he,s.actual,hu,hv])
  exact (mem_sdiff.mp s.off).2 (eq ▸ he)

theorem leaf : b.dirs.tests s.o = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun V hv => ?_
  obtain ⟨_,_,W,a,_⟩ := q.options_mem.mp (b.dirs.tests_sub _ hv)
  have h := s.edge
  have hc := q.block_spanning (mem_filter.mp s.hj.1).1 s.t
  have adj : (q.indexed T).Adj s.o s.v := by
    rw [a.full,mem_insert,mem_singleton] at h
    rcases h with eq|eq
    · rw [eq]
      exact a.flip.matched hc
    rw [eq]
    exact a.matched hc
  obtain ⟨e,he,hq⟩ := OnTree.realizes adj
  have eq := Sym2.map.injective q.U_inj (hq.trans s.actual.symm)
  rw [q.full_in_two s.hj s.ht s.h.1 s.t s.keeps,eq] at he
  exact (mem_sdiff.mp s.off).2 he

include s in
theorem group_iff (he : e ∈ H) :
    e ∈ b.groupEdges ↔ b.dirs.peer e ∈ b.dirs.untested (b.dirs.owner e) := by
  rw [groupEdges,mem_filter,and_iff_right he,HeavyDirections.grouped,s.grouped,inter_self]

include s in
theorem tried :
    b.trialCost = ∑ U ∈ J ∩ q.ordinary, testMass x U (b.dirs.tests U) := by
  have eq : H \ b.groupEdges = H.filter fun e => b.dirs.peer e ∈ b.dirs.chosen (b.dirs.owner e) := by
    ext e
    by_cases he : e ∈ H
    · have hh := b.dirs.held_mem.mpr ⟨e,he,rfl,rfl⟩
      rw [mem_sdiff,mem_filter,and_iff_right he,and_iff_right he,s.group_iff he,
        HeavyDirections.untested,mem_sdiff,and_iff_right hh,not_not]
    simp [he]
  have h := b.dirs.sum_held (fun U V =>
    if V ∈ b.dirs.chosen U then face x U V else 0)
  simp only [← sum_filter,filter_mem_eq_inter] at h
  rw [trialCost,eq]
  refine Eq.trans ?_ h.symm
  refine sum_congr rfl fun e he => ?_
  rw [cap,q.oriented_mass (b.dirs.actual _ (mem_filter.mp he).1)]
  rfl

include s in
theorem rises : b.groupRise = ∑ U ∈ J ∩ q.ordinary,
    ∑ V ∈ b.dirs.untested U, surcharge x V := by
  have h := b.dirs.sum_held (fun U V =>
    if V ∈ b.dirs.untested U then surcharge x V else 0)
  have sub (U) : b.dirs.untested U ⊆ b.dirs.held U := sdiff_subset
  simp only [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub _)] at h
  rw [groupRise,groupEdges,s.grouped]
  simpa only [HeavyDirections.grouped,inter_self] using h.symm

theorem extra_leaf (hu : U ∈ J ∩ q.ordinary) :
    (∑ V ∈ b.dirs.tests U, surcharge x V) +
    (∑ V ∈ b.dirs.untested U, surcharge x V) +
    (if U = s.o then surcharge x s.v else 0) ≤ q.extra U := by
  by_cases he : U = s.o
  · subst U
    rw [ite_eq_left rfl,HeavyDirections.tests,HeavyDirections.untested,
      sum_inter_add_sum_sdiff,add_comm,← sum_insert s.absent]
    have sub := insert_subset s.edge (b.dirs.held_sub s.o)
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => surcharge_nn _)).trans
      (q.extra_le s.hj.1 (mem_inter.mp hu).1 (mem_inter.mp hu).2)
  rw [ite_eq_right he,add_zero]
  exact b.dirs.increment_capacity s.hj.1 hu

theorem at_vertex (G : Edges n) (hx : x ∈ subtourLP n) (hq : q.Full)
    (hu : U ∈ J ∩ q.ordinary) :
    testMass x U (b.dirs.tests U) + (∑ V ∈ b.dirs.untested U, surcharge x V) +
    (if U = s.o then q.loss s.o + surcharge x s.v else 0) ≤
      b.dirs.testCharge G U + q.loss U + q.extra U - b.dirs.bypassShare G b.bypass U := by
  have h := b.dirs.test_debit G b.bypass hx hq s.hj.1 hu
  have h₁ := s.extra_leaf hu
  by_cases he : U = s.o
  · subst U
    rw [HeavyDirections.testSlot,s.leaf,ite_eq_right Finset.not_nonempty_empty] at h
    rw [ite_eq_left rfl] at h₁ ⊢
    rw [s.leaf] at h₁ ⊢
    linarith only [h,h₁]
  rw [ite_eq_right he] at h₁ ⊢
  have ht : b.dirs.testSlot U ≤ 1 := by unfold HeavyDirections.testSlot; split <;> norm_num
  linarith only [h,h₁,mul_le_mul_of_nonneg_right ht
    (q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2))]

theorem charged (G : Edges n) (hx : x ∈ subtourLP n) (hq : q.Full) :
    b.trialCost + b.groupRise + (q.loss s.o + surcharge x s.v) ≤
    (b.bill G).net + q.blockLosses J + q.overcharge J := by
  have hh := sum_le_sum (s := J ∩ q.ordinary) fun _ hu => s.at_vertex G hx hq hu
  simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq',ite_eq_left s.ho] at hh
  have hz : 0 ≤ (b.bill G).beyond := sum_nonneg fun U _ =>
    b.dirs.beyond_nn b.group b.main U
  rw [s.tried,s.rises,TestBill.net,b.shared_total G hx s.hj.1,blockLosses,overcharge]
  change 0 ≤ ∑ U ∈ J ∩ q.ordinary, b.dirs.beyond b.group b.main U at hz
  simp only [bill]
  linarith only [hh,hz]

end Single
end Reservations.Bands.Region.Schedule.OrientedBlock
#print axioms Reservations.Bands.Region.Schedule.OrientedBlock.Single.charged
