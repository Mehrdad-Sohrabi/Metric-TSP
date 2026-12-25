import Reservations.PathAdvanceTraceBill

/-!
# Double claims in a general retained forest

Failure of the single-price test forces two eligible links, each
with strictly positive residual price. The joint cut at their owner
then bounds this entire cost by its own pendant mass.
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
open MissBatch (betaFacts)
variable (M : q.BranchBatch H T J)

def traceDoubles := M.claimants \ M.simpleClaims

theorem trace_pair (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ M.traceDoubles) :
    ∃ e f, e ≠ f ∧ M.fiber U = {e,f} ∧
      q.branchEligible H T J U (M.tip e) ∧ q.branchEligible H T J U (M.tip f) := by
  obtain ⟨uc,no⟩ := mem_sdiff.mp hu
  obtain ⟨own,e,he,ok⟩ := mem_filter.mp uc
  have bad : face x U (M.tip e)-surcharge x (M.tip e)-q.loss U < M.traceDue U :=
    lt_of_not_ge fun h => no (mem_filter.mpr ⟨uc,e,he,ok,h⟩)
  have nn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (M.exceptional U).card)
    betaFacts.2.2.2.2.2.2.2.2
  unfold traceDue at bad
  have other : ∃ f ∈ M.fiber U, e ≠ f := by
    by_contra! h
    have eq : M.fiber U = {e} :=
      Subset.antisymm (fun f hf => mem_singleton.mpr (h f hf).symm) (singleton_subset_iff.mpr he)
    rw [M.fee_one eq] at bad
    linarith only [bad,nn]
  obtain ⟨f,hf,ne⟩ := other
  have eq := (eq_of_subset_of_card_le (insert_subset he (singleton_subset_iff.mpr hf))
    (by rw [card_pair ne];exact M.degree (M.sub own))).symm
  refine ⟨e,f,ne,eq,ok,?_⟩
  by_contra ineligible
  have count : (1:ℝ) ≤ (M.exceptional U).card := by
    exact_mod_cast (show 1 ≤ (M.exceptional U).card from
      card_pos.mpr ⟨f,mem_filter.mpr ⟨hf,ineligible⟩⟩)
  have a := M.assigned hf
  rw [M.fee_pair ne eq] at bad
  linarith only [bad,q.raw_deficit hx hq M.path.rel.1 a.owner a.usable_link,
    mul_le_mul_of_nonneg_right count betaFacts.2.2.2.2.2.2.2.2]

theorem trace_cap (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ M.traceDoubles) :
    M.traceDue U ≤ 2*(Column.f:ℝ) := by
  obtain ⟨e,f,ne,eq,_⟩ := M.trace_pair hx hq hu
  have r := M.rough hx hq U
  rw [eq,card_pair ne,Nat.cast_ofNat] at r
  unfold traceDue
  exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg (M.exceptional U).card) betaFacts.2.2.2.2.2.2.2.2)).trans r

theorem trace_mass (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ M.traceDoubles) :
    M.traceDue U ≤ q.branchMass H T J U := by
  obtain ⟨e,f,ne,eq,ok,ok'⟩ := M.trace_pair hx hq hu
  have he : e ∈ M.fiber U := by rw [eq]; simp
  have hf : f ∈ M.fiber U := by rw [eq]; simp
  have a := M.assigned he
  have b := M.assigned hf
  have nn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (M.exceptional U).card)
    betaFacts.2.2.2.2.2.2.2.2
  have loss := q.loss_nn hx (q.ordinary_final (mem_inter.mp a.owner).2)
  have bound : M.traceDue U ≤
      (face x U (M.tip e)-surcharge x (M.tip e)-q.loss U) +
      (face x U (M.tip f)-surcharge x (M.tip f)-q.loss U) :=
    (sub_le_self _ nn).trans_eq (M.fee_pair ne eq)
  have bad (i) (hi : i ∈ M.fiber U) (good : q.branchEligible H T J U (M.tip i)) :
      face x U (M.tip i)-surcharge x (M.tip i)-q.loss U < M.traceDue U :=
    lt_of_not_ge fun h => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,i,hi,good,h⟩)
  by_cases h₁ : 1 ≤ pairSum x U (M.tip e)
  · rw [show face x U (M.tip e) = 0 by rw [face,min_eq_left h₁,sub_self]] at bound
    linarith only [bad f hf ok',bound,loss,surcharge_nn (x:=x) (M.tip e)]
  by_cases h₂ : 1 ≤ pairSum x U (M.tip f)
  · rw [show face x U (M.tip f) = 0 by rw [face,min_eq_left h₂,sub_self]] at bound
    linarith only [bad e he ok,bound,loss,surcharge_nn (x:=x) (M.tip f)]
  rw [face,face,min_eq_right (le_of_not_ge h₁),min_eq_right (le_of_not_ge h₂)] at bound
  linarith only [bound,loss,a.pair_mass b ok ok' hx ne,
    surcharge_nn (x:=x) (M.tip e),surcharge_nn (x:=x) (M.tip f)]

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.trace_mass
