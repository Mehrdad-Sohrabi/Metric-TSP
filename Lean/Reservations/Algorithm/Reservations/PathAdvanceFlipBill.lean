import Reservations.PathAdvanceFlipTips

/-!
# The reverse cut bill

Each reversed tip carries at most two incoming links and every
interior loss is used at most twice. The reverse bill uses the
same non-isolate bridge pool as the forward bill.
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

namespace BranchBatch.TracePlan
variable {M : q.BranchBatch H T J} (A : M.TracePlan)
open MissBatch (betaFacts scaled)
open Paths.Price (eps)

theorem tip_degree (hl : L ∈ J ∩ q.ordinary) :
    (A.reversals.filter fun V => A.peer V = L).card ≤ 2 := by
  obtain ⟨lj,lo⟩ := mem_inter.mp hl
  rw [← q.ordinary_degree (mem_filter.mp M.path.rel.1).1 lj lo]
  refine card_le_card fun V hv => ?_
  obtain ⟨vr,h⟩ := mem_filter.mp hv
  have a := A.arrow (mem_filter.mp vr).1
  rw [← h]
  exact usable_symm (mem_inter.mp a.owner).1 a.usable_link

theorem tip_face (hx : x ∈ subtourLP n) (hv : V ∈ M.traceSingles) : M.traceDue V ≤ face x V (A.peer V) := by
  have fee := A.payment V hv
  have h := (mem_inter.mp (M.claimant_sub (M.trace_sub hv))).2
  unfold peer
  linarith only [fee,surcharge_nn (x:=x) (M.tip (A.link V)),
    q.loss_nn hx (q.ordinary_final h)]

theorem turn_loss (hx : x ∈ subtourLP n) :
    (∑ U ∈ A.reversals, q.loss (A.peer U)) ≤ 2*q.hardLoss J := by
  have maps : ∀ U ∈ A.reversals, A.peer U ∈ J ∩ q.ordinary :=
    fun _ hu => (A.reverse hu).owner
  rw [q.hard_eq M.path.rel,blockLosses,mul_sum,← sum_fiberwise_of_maps_to
    (g:=A.peer) maps (fun U => q.loss (A.peer U))]
  refine sum_le_sum fun L hl => ?_
  have eq (V) (hv : V ∈ A.reversals.filter fun U => A.peer U = L) :
      q.loss (A.peer V) = q.loss L := congrArg _ (mem_filter.mp hv).2
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast A.tip_degree hl)
    (q.loss_nn hx (q.ordinary_final (mem_inter.mp hl).2))

namespace ReturnPlan
variable {A} (B : A.ReturnPlan)

theorem far_cap (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hz : Z ∈ J) :
    (∑ U ∈ A.reversals.filter (fun U => B.far U = Z), B.cost U) ≤ unitVa x Z := by
  let L := A.reversals.filter fun U => B.far U = Z
  have h : L.card ≤ 2 := B.hits_le zero hz
  change (∑ U ∈ L, B.cost U) ≤ _
  rcases (show L.card = 0 ∨ L.card = 1 ∨ L.card = 2 by omega) with hh|hh|hh
  · rw [card_eq_zero.mp hh,sum_empty]
    exact q.unitVa_nn_at hx (q.blocks.sub _ (mem_filter.mp M.path.rel.1).1 hz)
  · obtain ⟨U,hu⟩ := card_eq_one.mp hh
    obtain ⟨hU,eq⟩ := mem_filter.mp (show U ∈ L by rw [hu];simp)
    rw [hu,sum_singleton,← eq]
    exact (A.reverse hU).debit_unit (B.segment U hU) (M.trace_iso (mem_filter.mp hU).1) hx
  obtain ⟨U,V,ne,hUV⟩ := card_eq_two.mp hh
  obtain ⟨hU,e₁⟩ := mem_filter.mp (show U ∈ L by rw [hUV];simp)
  obtain ⟨hV,e₂⟩ := mem_filter.mp (show V ∈ L by rw [hUV];simp)
  rw [hUV,sum_pair ne,← e₁]
  exact B.far_joint zero hU hV (e₂.trans e₁.symm) ne hx

theorem far_total (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) :
    (∑ U ∈ A.reversals, B.cost U) ≤ (∑ V ∈ J \ q.isolates J, unitVa x V) := by
  have sub (U) (hu : U ∈ A.reversals) : B.far U ∈ J \ q.isolates J :=
    mem_sdiff.mpr ⟨B.far_mem hu,(B.segment U hu).apart⟩
  rw [← sum_fiberwise_of_maps_to (g:=B.far) sub B.cost]
  exact sum_le_sum fun _ hz => B.far_cap zero hx (mem_sdiff.mp hz).1

theorem coverage (hx : x ∈ subtourLP n) :
    (∑ U ∈ A.reversals, ∑ V ∈ B.inside U, q.loss V) ≤ 2*M.freeLoss := by
  have eq (U) (hu : U ∈ A.reversals) :
      (∑ V ∈ B.inside U, q.loss V) = ∑ V ∈ M.free, if V ∈ B.inside U then q.loss V else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (B.free U hu)]
  rw [sum_congr rfl eq,sum_comm,freeLoss,mul_sum]
  refine sum_le_sum fun V hv => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hp : ((B.passing V).card:ℝ) ≤ 2 := by exact_mod_cast B.passing_two V
  exact mul_le_mul_of_nonneg_right hp
    (q.loss_nn hx (q.ordinary_final (mem_inter.mp (mem_sdiff.mp hv).1).2))

theorem spread (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ A.reversals) :
    M.traceRate U ≤ ((Column.R:ℝ)-1) +
      (Paths.Price.bp:ℝ)*(q.loss (A.peer U) + ∑ V ∈ B.inside U, q.loss V) +
      B.cost U + M.singleFees (A.peer U) := by
  have a := A.reverse hu
  have us := (mem_filter.mp hu).1
  have h₁ := a.face_bound (B.segment U hu) (B.outside U hu) hx
  have hl : 0 ≤ q.loss (A.peer U) + ∑ V ∈ B.inside U, q.loss V :=
    add_nonneg (q.loss_nn hx (q.ordinary_final (mem_inter.mp a.owner).2))
      (sum_nonneg fun _ h => q.loss_nn hx
        (q.ordinary_final (mem_inter.mp ((B.segment U hu).inside h)).2))
  have h₂ : 0 ≤ B.cost U := le_min betaFacts.1
    (mul_nonneg (by norm_num [Paths.Price.eps,Column.f]) (le_max_left _ _))
  have h₃ := M.singleFees_le hx (A.peer U)
  have h₄ := M.single_cap hx hq (mem_sdiff.mp us).1
  rcases le_total (eps:ℝ) ((Paths.Price.bp:ℝ)*q.isolateMass J (A.peer U)) with h|h
  · rw [min_eq_left h] at h₃
    obtain ⟨_,hb,_,_,_,_,he,_⟩ := betaFacts
    rw [traceRate]
    linarith only [h₂,h₃,he,mul_nonneg hb hl,mul_le_mul_of_nonneg_left h₄ tariff_values.2.1]
  rw [min_eq_right h] at h₃
  have hp := A.tip_face hx us
  rw [face,pairSum_comm] at hp
  have h₅ : M.traceRate U ≤ ((Column.R:ℝ)-1) + (Paths.Price.bp:ℝ)*
      ((q.loss (A.peer U) + ∑ V ∈ B.inside U, q.loss V)+q.isolateMass J (A.peer U)) +
      B.cost U := by
    unfold traceRate cost tipDebit
    refine scaled (add_nonneg hl (isolateMass_nn hx)) h₄ ?_
    exact hp.trans h₁
  linarith only [h₃,h₅]

include B in
theorem ordinary_sum (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ V ∈ A.reversals, M.traceRate V) ≤
    (∑ V ∈ A.reversals, (((Column.R:ℝ)-1)+M.singleFees (A.peer V))) +
      (Paths.Price.bp:ℝ)*(2*q.hardLoss J + 2*M.freeLoss) + (∑ W ∈ J \ q.isolates J, unitVa x W) := by
  have h := sum_le_sum (s:=A.reversals) fun _ hv => B.spread hx hq hv
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    ← mul_sum,sum_add_distrib] at h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have hh := mul_le_mul_of_nonneg_left (add_le_add (A.turn_loss hx) (B.coverage hx))
    betaFacts.2.1
  linarith only [h,hh,B.far_total zero hx]

end ReturnPlan
end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.ReturnPlan.ordinary_sum
