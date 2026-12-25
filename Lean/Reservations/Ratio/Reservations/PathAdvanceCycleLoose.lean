import Reservations.PathAdvanceBranchNet
import Reservations.PathTodayLivePressure

/-!
# Reserving the ordinary loss at the open end of each skipped string

If a failed assignment uses the unique heavy edge at its owner, then
there cannot be a test there. In this case the loss credit used for a
second incidence remains available to the circuit calculation.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace BranchBatch
variable (M : q.BranchBatch H T J)

def loose := (J ∩ q.ordinary).filter fun U => U ∉ M.owners ∨ q.valence H U ≤ 1
def looseLoss := ∑ U ∈ M.loose, q.loss U

theorem loose_sub : M.loose ⊆ J ∩ q.ordinary := filter_subset _ _

theorem loose_nn (hx : x ∈ subtourLP n) : 0 ≤ M.looseLoss :=
  sum_nonneg fun _ h => q.loss_nn hx (q.ordinary_final (mem_inter.mp (M.loose_sub h)).2)

theorem light_miss (D : q.HeavyDirections J H T) (he : e ∈ M.fiber U) (h : q.valence H U ≤ 1) :
    D.tests U = ∅ ∧ M.fiber U = {e} := by
  let a := M.assigned he
  have eU : e ∈ q.linksAt H U :=
    mem_filter.mpr ⟨(mem_sdiff.mp a.edge).1,by rw [a.labelEq];simp⟩
  change (q.linksAt H U).card ≤ 1 at h
  have single := card_le_one.mp h
  constructor
  · refine eq_empty_iff_forall_notMem.mpr fun Z hz => ?_
    obtain ⟨f,hf,ho,hp⟩ := D.held_mem.mp (mem_inter.mp hz).1
    have fU : f ∈ q.linksAt H U := mem_filter.mpr ⟨hf,by rw [D.actual _ hf,ho]; simp⟩
    have tr := D.tested_edge M.path.keeps hf (by rw [ho,hp]; exact (mem_inter.mp hz).2)
    exact (mem_sdiff.mp a.edge).2 ((single _ fU _ eU) ▸ tr)
  refine Subset.antisymm (fun f hf => mem_singleton.mpr (single _ ?_ _ eU))
    (singleton_subset_iff.mpr he)
  exact mem_filter.mpr ⟨(mem_sdiff.mp (M.assigned hf).edge).1,by rw [(M.assigned hf).labelEq];simp⟩

theorem local_loose (D : q.HeavyDirections J H T) (G : Edges n) (K : Finset (Piece n))
    (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ J ∩ q.ordinary) :
    testMass x U (D.tests U) + (∑ e ∈ M.fiber U, (1-q.cap e)) +
      (if U ∈ M.loose then q.loss U else 0) ≤
      D.testCharge G U + 2*q.loss U + q.extra U - D.bypassShare G K U + M.due U := by
  have base := M.local_test D G K hx hq hu
  by_cases ho : U ∈ M.owners
  swap
  · rw [ite_eq_left (show U ∈ M.loose from mem_filter.mpr ⟨hu,.inl ho⟩)]
    rw [ite_eq_left (show U ∈ M.free from mem_sdiff.mpr ⟨hu,ho⟩)] at base
    exact base
  by_cases hd : q.valence H U ≤ 1
  swap
  · rw [ite_eq_right (show U ∉ M.loose from fun h =>
      (mem_filter.mp h).2.elim (fun no => no ho) hd)]
    rw [ite_eq_right (show U ∉ M.free from fun h => (mem_sdiff.mp h).2 ho)] at base
    exact base
  obtain ⟨e,he⟩ := (mem_filter.mp ho).2
  obtain ⟨empty,one⟩ := M.light_miss D he hd
  have test := D.test_debit G K hx hq M.path.rel.1 hu
  have sur : surcharge x (M.tip e) ≤ q.extra U := by
    have lim := q.extra_le M.path.rel.1 (mem_inter.mp hu).1 (mem_inter.mp hu).2
    exact (single_le_sum (f:=surcharge x) (fun _ _ => surcharge_nn _)
      (M.assigned he).usable_link).trans lim
  rw [HeavyDirections.testSlot,empty,sum_empty,ite_eq_right Finset.not_nonempty_empty] at test
  rw [ite_eq_left (show U ∈ M.loose from mem_filter.mpr ⟨hu,.inr hd⟩),empty,
    due,one,sum_singleton,sum_singleton]
  linarith only [test,sur]

theorem loose_ledger (D : q.OrientedBlock J H T) (G : Edges n)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.dirs.Saturated) :
    (∑ e ∈ H, (1-q.cap e)) + M.looseLoss ≤
      (D.bill G).shared + q.blockLosses J + q.overcharge J - (D.bill G).dPlus +
      q.hardLoss J + ∑ U ∈ M.owners, M.due U := by
  have h := sum_le_sum (s:=J ∩ q.ordinary) fun _ hu => M.local_loose D.dirs G D.bypass hx hq hu
  have h₁ : (∑ U ∈ J ∩ q.ordinary, ∑ e ∈ M.fiber U, (1-q.cap e)) =
      ∑ e ∈ H \ q.trialEdges T J, (1-q.cap e) :=
    sum_fiberwise_of_maps_to (g:=M.pick) (fun e he => (M.valid e he).owner) _
  have h₂ : (∑ U ∈ M.owners, M.due U) = ∑ U ∈ J ∩ q.ordinary, M.due U := by
    apply sum_subset M.sub
    intro U hu hn
    have he : M.fiber U = ∅ := not_nonempty_iff_eq_empty.mp fun h =>
      hn (mem_filter.mpr ⟨hu,h⟩)
    rw [due,he,sum_empty]
  have hf : M.loose ⊆ J ∩ q.ordinary := M.loose_sub
  rw [sum_add_distrib,sum_add_distrib,D.dirs.tested_loss M.path.keeps hs,h₁,
    sum_inter_add_sum_sdiff,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hf,
    sum_add_distrib,sum_sub_distrib (s:=J ∩ q.ordinary),sum_add_distrib,sum_add_distrib,← mul_sum] at h
  rw [D.shared_total G hx M.path.rel.1,q.hard_eq M.path.rel,blockLosses,
    overcharge,looseLoss,h₂]
  simp only [OrientedBlock.bill]
  linarith only [h]


end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.loose_ledger
