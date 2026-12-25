import Reservations.PathAdvanceTracePlan

/-!
# Pricing unobstructed single claims

Every interior loss is used at most twice. Far tip debits share
bridge credit. Isolate charges remain clipped separately.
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
open Paths.Price (eps)
open MissBatch (solo betaFacts clip_total scaled)
variable (M : q.BranchBatch H T J)

def singleFees (_M : q.BranchBatch H T J) (U) := ∑ W ∈ q.isolates J, solo (q.bond q.F U W)

theorem singleFees_le (hx : x ∈ subtourLP n) (U) :
    min (eps:ℝ) ((Paths.Price.bp:ℝ)*q.isolateMass J U) ≤ M.singleFees U := by
  rw [isolateMass,mul_sum]
  exact clip_total (fun _ _ => mul_nonneg betaFacts.2.1 (q.bond_nn hx ..)) betaFacts.1

namespace TracePlan
variable {M} (A : M.TracePlan)

theorem far_mem (hu : U ∈ M.traceSingles) : A.far U ∈ J := (A.segment U hu).tip

theorem far_cap (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hz : Z ∈ J) :
    (∑ U ∈ M.traceSingles.filter (fun U => A.far U = Z), A.cost U) ≤ unitVa x Z := by
  let L := M.traceSingles.filter fun U => A.far U = Z
  have h : L.card ≤ 2 := A.hits_le Z
  change (∑ U ∈ L, A.cost U) ≤ _
  rcases (show L.card = 0 ∨ L.card = 1 ∨ L.card = 2 by omega) with hh|hh|hh
  · rw [card_eq_zero.mp hh,sum_empty]
    exact q.unitVa_nn_at hx (q.blocks.sub _ (mem_filter.mp M.path.rel.1).1 hz)
  · obtain ⟨U,hu⟩ := card_eq_one.mp hh
    obtain ⟨hU,eq⟩ := mem_filter.mp (show U ∈ L by rw [hu];simp)
    rw [hu,sum_singleton,← eq]
    exact (A.arrow hU).debit_unit (A.segment U hU) (M.trace_iso hU) hx
  obtain ⟨U,V,ne,hUV⟩ := card_eq_two.mp hh
  obtain ⟨hU,e₁⟩ := mem_filter.mp (show U ∈ L by rw [hUV];simp)
  obtain ⟨hV,e₂⟩ := mem_filter.mp (show V ∈ L by rw [hUV];simp)
  rw [hUV,sum_pair ne,← e₁]
  exact A.far_joint zero hU hV (e₂.trans e₁.symm) ne hx

theorem far_total (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) :
    (∑ U ∈ M.traceSingles, A.cost U) ≤ (∑ V ∈ J \ q.isolates J, unitVa x V) := by
  have sub (U) (hu : U ∈ M.traceSingles) : A.far U ∈ J \ q.isolates J :=
    mem_sdiff.mpr ⟨A.far_mem hu,(A.segment U hu).apart⟩
  rw [← sum_fiberwise_of_maps_to (g:=A.far) sub A.cost]
  exact sum_le_sum fun _ hz => A.far_cap zero hx (mem_sdiff.mp hz).1

theorem spread (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ M.traceSingles) :
    M.traceRate U ≤ ((Column.R:ℝ)-1) + (Paths.Price.bp:ℝ)*(∑ V ∈ A.inside U, q.loss V) +
      A.cost U + M.singleFees U := by
  have a := A.arrow hu
  have h₁ := a.face_bound (A.segment U hu) (A.outside U hu) hx
  have hl : 0 ≤ ∑ V ∈ A.inside U, q.loss V :=
    sum_nonneg fun _ h => q.loss_nn hx (q.ordinary_final (mem_inter.mp ((A.segment U hu).inside h)).2)
  have h₂ : 0 ≤ A.cost U := le_min betaFacts.1
    (mul_nonneg (by norm_num [Paths.Price.eps,Column.f]) (le_max_left _ _))
  have h₃ := M.singleFees_le hx U
  have h₄ := M.single_cap hx hq (mem_sdiff.mp hu).1
  rcases le_total (eps:ℝ) ((Paths.Price.bp:ℝ)*q.isolateMass J U) with h|h
  · rw [min_eq_left h] at h₃
    obtain ⟨_,hb,_,_,_,_,he,_⟩ := betaFacts
    rw [traceRate]
    linarith only [h₂,h₃,he,mul_nonneg hb hl,mul_le_mul_of_nonneg_left h₄ tariff_values.2.1]
  rw [min_eq_right h] at h₃
  have h₅ : M.traceRate U ≤ ((Column.R:ℝ)-1) +
      (Paths.Price.bp:ℝ)*((∑ V ∈ A.inside U, q.loss V)+q.isolateMass J U) + A.cost U := by
    unfold traceRate cost tipDebit
    refine scaled (add_nonneg hl (isolateMass_nn hx)) h₄ ?_
    linarith only [h₁,A.payment U hu,surcharge_nn (x:=x) (M.tip (A.link U))]
  linarith only [h₃,h₅]

theorem coverage (hx : x ∈ subtourLP n) :
    (∑ U ∈ M.traceSingles, ∑ V ∈ A.inside U, q.loss V) ≤ 2*M.freeLoss := by
  have eq (U) (hu : U ∈ M.traceSingles) :
      (∑ V ∈ A.inside U, q.loss V) = ∑ V ∈ M.free, if V ∈ A.inside U then q.loss V else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (A.inside_free U hu)]
  rw [sum_congr rfl eq,sum_comm,freeLoss,mul_sum]
  refine sum_le_sum fun V hv => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hp : ((A.passing V).card:ℝ) ≤ 2 := by exact_mod_cast A.passing_le V
  exact mul_le_mul_of_nonneg_right hp
    (q.loss_nn hx (q.ordinary_final (mem_inter.mp (mem_sdiff.mp hv).1).2))

end TracePlan

theorem trace_bill (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.traceSingles, M.traceRate U) ≤
      (M.traceSingles.card:ℝ)*((Column.R:ℝ)-1) + M.freeLoss + (∑ V ∈ J \ q.isolates J, unitVa x V) +
      ∑ U ∈ M.traceSingles, M.singleFees U := by
  obtain ⟨A⟩ := M.has_trace
  have h := sum_le_sum (s:=M.traceSingles) fun _ hu => A.spread hx hq hu
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
  have hh := mul_le_mul_of_nonneg_left (A.coverage hx) betaFacts.2.1
  have hb : 2*(Paths.Price.bp:ℝ) ≤ 1 := by linarith only [betaFacts.2.1,betaFacts.2.2.1]
  linarith only [h,hh,A.far_total zero hx,mul_le_mul_of_nonneg_right hb (M.free_nn hx)]

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.trace_bill
