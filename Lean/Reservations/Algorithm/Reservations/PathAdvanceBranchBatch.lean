import Reservations.PathAdvanceBranchFaces

/-!
# Signed ledger for an arbitrary heavy forest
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

structure BranchBatch (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) where
  path : q.BranchForest H T J
  pick : Label q.final.card → Piece n
  tip : Label q.final.card → Piece n
  valid : ∀ e ∈ H \ q.trialEdges T J, q.BranchArrow H T J e (pick e) (tip e)

theorem BranchForest.has_batch (b : q.BranchForest H T J) : Nonempty (q.BranchBatch H T J) := by
  choose! p t h using fun e he => b.assign (e:=e) he
  exact ⟨b,p,t,h⟩

namespace BranchBatch
variable (M : q.BranchBatch H T J)

def fiber (U) := (H \ q.trialEdges T J).filter fun e => M.pick e = U
def owners := (J ∩ q.ordinary).filter fun U => (M.fiber U).Nonempty
def free := (J ∩ q.ordinary) \ M.owners
def freeLoss := ∑ U ∈ M.free, q.loss U
def due (U) := ∑ e ∈ M.fiber U, (1-q.cap e-surcharge x (M.tip e)-q.loss U)
def rate (U) := (1+Paths.Global.T)*M.due U

theorem sub : M.owners ⊆ J ∩ q.ordinary := filter_subset _ _
theorem assigned (he : e ∈ M.fiber U) : q.BranchArrow H T J e U (M.tip e) := by
  obtain ⟨he,hh⟩ := mem_filter.mp he
  exact hh ▸ M.valid e he

theorem degree (hu : U ∈ J ∩ q.ordinary) : (M.fiber U).card ≤ 2 := by
  have sub : M.fiber U ⊆ q.linksAt H U := by
    intro e he
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp he).1).1,by rw [(M.assigned he).labelEq];simp⟩
  exact (card_le_card sub).trans (q.ordinary_small M.path.rel.1 M.path.base
    (mem_inter.mp hu).1 (mem_inter.mp hu).2)

theorem split (hu : U ∈ M.owners) :
    (∃ e, M.fiber U = {e}) ∨ ∃ e f, e ≠ f ∧ M.fiber U = {e,f} := by
  have ht := M.degree (M.sub hu)
  have hn := card_pos.mpr (mem_filter.mp hu).2
  rcases (by omega : (M.fiber U).card = 1 ∨ (M.fiber U).card = 2) with h|h
  · exact .inl (card_eq_one.mp h)
  exact .inr (card_eq_two.mp h)

theorem sum_fibers {α : Type} [AddCommMonoid α] (v : Label q.final.card → α) :
    (∑ U ∈ M.owners, ∑ e ∈ M.fiber U, v e) = ∑ e ∈ H \ q.trialEdges T J, v e := by
  exact sum_fiberwise_of_maps_to (g:=M.pick) (fun e he =>
    mem_filter.mpr ⟨(M.valid e he).owner,⟨e,mem_filter.mpr ⟨he,rfl⟩⟩⟩) v

theorem total :
    (∑ U ∈ M.owners, (M.fiber U).card) = (H \ q.trialEdges T J).card := by
  simpa using M.sum_fibers (fun _ => 1 : Label q.final.card → ℕ)

theorem fee_one (he : M.fiber U = {e}) :
    M.due U = face x U (M.tip e) - surcharge x (M.tip e) - q.loss U := by
  have ha := M.assigned (show e ∈ M.fiber U by rw [he];simp)
  rw [due,he,sum_singleton,cap,q.oriented_mass ha.labelEq]
  rfl

theorem fee_pair {f : Label q.final.card} (hne : e ≠ f) (he : M.fiber U = {e,f}) :
    M.due U = (face x U (M.tip e)-surcharge x (M.tip e)-q.loss U) +
      (face x U (M.tip f)-surcharge x (M.tip f)-q.loss U) := by
  have ha := M.assigned (show e ∈ M.fiber U by rw [he];simp)
  have hb := M.assigned (show f ∈ M.fiber U by rw [he];simp)
  rw [due,he,sum_pair hne,cap,cap,q.oriented_mass ha.labelEq,q.oriented_mass hb.labelEq]
  rfl
theorem local_test (D : q.HeavyDirections J H T) (G : Edges n) (K : Finset (Piece n))
    (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ J ∩ q.ordinary) :
    testMass x U (D.tests U) + (∑ e ∈ M.fiber U, (1-q.cap e)) +
      (if U ∈ M.free then q.loss U else 0) ≤
      D.testCharge G U + 2*q.loss U + q.extra U - D.bypassShare G K U + M.due U := by
  have hj := M.path.rel.1
  have hn := q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)
  by_cases h : U ∈ M.owners
  · rw [ite_eq_right (show U ∉ M.free from fun he => (mem_sdiff.mp he).2 h),add_zero]
    rcases M.split h with ⟨e,he⟩|⟨e,f,hne,he⟩
    · have a := (M.assigned (show e ∈ M.fiber U by rw [he];simp))
      have ht := a.one_site D G K hx hq hu
      rw [ite_eq_left rfl] at ht
      rw [M.fee_one he,he,sum_singleton,cap,q.oriented_mass a.labelEq,← face]
      linarith only [ht]
    have a := (M.assigned (show e ∈ M.fiber U by rw [he];simp))
    have b := (M.assigned (show f ∈ M.fiber U by rw [he];simp))
    have empty : D.tests U = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun Z hz => ?_
      have hZ := D.held_sub U (mem_inter.mp hz).1
      rw [a.full_pair b hne,mem_insert,mem_singleton] at hZ
      exact hZ.elim (fun w => a.absent D (w ▸ hz)) (fun w => b.absent D (w ▸ hz))
    have hh := D.test_debit G K hx hq hj hu
    have hs := q.extra_le hj (mem_inter.mp hu).1 (mem_inter.mp hu).2
    rw [a.full_pair b hne,sum_pair (a.different b hne)] at hs
    rw [HeavyDirections.testSlot,empty,sum_empty,ite_eq_right Finset.not_nonempty_empty] at hh
    rw [empty,M.fee_pair hne he,he,sum_pair hne,cap,cap,q.oriented_mass a.labelEq,
      q.oriented_mass b.labelEq]
    unfold face
    linarith only [hs,hh]
  have he : M.fiber U = ∅ := not_nonempty_iff_eq_empty.mp fun h' => h (mem_filter.mpr ⟨hu,h'⟩)
  have hs := D.increment_capacity hj hu
  have ht : D.testSlot U ≤ 1 := by rw [HeavyDirections.testSlot];split <;> norm_num
  have hh : 0 ≤ ∑ Y ∈ D.untested U, surcharge x Y := sum_nonneg fun _ _ => surcharge_nn _
  rw [due,he,sum_empty,sum_empty,ite_eq_left (show U ∈ M.free from mem_sdiff.mpr ⟨hu,h⟩)]
  linarith only [D.test_debit G K hx hq hj hu,hs,hh,mul_le_mul_of_nonneg_right ht hn]

theorem ledger (D : q.OrientedBlock J H T) (G : Edges n)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.dirs.Saturated) :
    (∑ e ∈ H, (1-q.cap e)) + M.freeLoss ≤
      (D.bill G).shared + q.blockLosses J + q.overcharge J - (D.bill G).dPlus +
      q.hardLoss J + ∑ U ∈ M.owners, M.due U := by
  have h := sum_le_sum (s:=J ∩ q.ordinary) fun _ hu => M.local_test D.dirs G D.bypass hx hq hu
  have h₁ : (∑ U ∈ J ∩ q.ordinary, ∑ e ∈ M.fiber U, (1-q.cap e)) =
      ∑ e ∈ H \ q.trialEdges T J, (1-q.cap e) :=
    sum_fiberwise_of_maps_to (g:=M.pick) (fun e he => (M.valid e he).owner) _
  have h₂ : (∑ U ∈ M.owners, M.due U) = ∑ U ∈ J ∩ q.ordinary, M.due U := by
    apply sum_subset M.sub
    intro U hu hn
    have he : M.fiber U = ∅ := not_nonempty_iff_eq_empty.mp fun h =>
      hn (mem_filter.mpr ⟨hu,h⟩)
    rw [due,he,sum_empty]
  have hf : M.free ⊆ J ∩ q.ordinary := sdiff_subset
  rw [sum_add_distrib,sum_add_distrib,D.dirs.tested_loss M.path.keeps hs,h₁,
    sum_inter_add_sum_sdiff,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hf,
    sum_add_distrib,sum_sub_distrib (s:=J ∩ q.ordinary),sum_add_distrib,sum_add_distrib,← mul_sum] at h
  rw [D.shared_total G hx M.path.rel.1,q.hard_eq M.path.rel,blockLosses,
    overcharge,freeLoss,h₂]
  simp only [OrientedBlock.bill]
  linarith only [h]

theorem free_nn (hx : x ∈ subtourLP n) : 0 ≤ M.freeLoss :=
  sum_nonneg fun _ h => q.loss_nn hx (q.ordinary_final (mem_inter.mp (mem_sdiff.mp h).1).2)

end BranchBatch

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.ledger
