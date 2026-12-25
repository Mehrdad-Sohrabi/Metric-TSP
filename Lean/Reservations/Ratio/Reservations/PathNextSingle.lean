import Reservations.PathNextIntervals

/-!
# §6.7. All far tips at once, and charging three single owners

Each tip receives at most two claims. A common tip receives their
joint debit, which is covered by the same allowance as a single debit.
The factor one third also suffices to pay for the isolate masses.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

theorem tip_third {v m r : ℝ} (hm : 0 ≤ m)
    (hf : v ≤ (Column.f:ℝ)) (hs : v ≤ m+r) :
    (1+Paths.Global.T)*v ≤ ((Column.R:ℝ)-1) + m/3 +
      min (Paths.Price.eps:ℝ) (((Paths.Price.eps:ℝ)/Column.f)*r) := by
  have hp : (1+Paths.Global.T)*(Column.f:ℝ) = (Column.R:ℝ)-1+Paths.Price.eps ∧
      0 ≤ (Paths.Price.eps:ℝ)/Column.f ∧ (Paths.Price.eps:ℝ)/Column.f ≤ 1/3 ∧
      (Paths.Price.eps:ℝ)/Column.f ≤ 1 + Paths.Global.T ∧
      (Paths.Price.eps:ℝ)/Column.f * Column.f = Paths.Price.eps := by
    norm_num [Paths.Global.T,Paths.Price.T,Paths.Price.eps,Column.R,Column.B,Column.f,
      Column.v,Column.zeta,Column.mu,Column.rho]
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hp
  rw [← sub_le_iff_le_add']
  refine le_min ?_ ?_
  · linarith only [h₀,hm,mul_le_mul_of_nonneg_left hf tariff_values.2.1]
  linarith only [h₀,h₄,mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr h₃),
    mul_le_mul_of_nonneg_left hs h₁,mul_le_mul_of_nonneg_right h₂ hm]

namespace MissBatch
variable {B : q.BlockTrees} (M : q.MissBatch H T J)

namespace Intervals
variable {M} (A : M.Intervals)

theorem far_cap (hx : x ∈ subtourLP n) (hz : Z ∈ J) :
    (∑ U ∈ M.singles.filter (fun U => A.far U = Z), A.cost U) ≤ unitVa x Z := by
  let L := M.singles.filter fun U => A.far U = Z
  have h : L.card ≤ 2 := A.hits_le hz
  change (∑ U ∈ L, A.cost U) ≤ _
  rcases (show L.card = 0 ∨ L.card = 1 ∨ L.card = 2 by omega) with hh|hh|hh
  · rw [card_eq_zero.mp hh,sum_empty]
    exact q.unitVa_nn_at hx (q.blocks.sub _ (mem_filter.mp M.path.g.rel.1).1 hz)
  · obtain ⟨U,hu⟩ := card_eq_one.mp hh
    obtain ⟨hU,eq⟩ := mem_filter.mp (show U ∈ L by rw [hu];simp)
    rw [hu,sum_singleton,← eq]
    exact (A.arrow hU).debit_unit (A.segment U hU) hx
  obtain ⟨U,V,ne,hUV⟩ := card_eq_two.mp hh
  obtain ⟨hU,e₁⟩ := mem_filter.mp (show U ∈ L by rw [hUV];simp)
  obtain ⟨hV,e₂⟩ := mem_filter.mp (show V ∈ L by rw [hUV];simp)
  rw [hUV,sum_pair ne,← e₁]
  exact A.far_joint hU hV (e₂.trans e₁.symm) ne hx

theorem far_total (hx : x ∈ subtourLP n) :
    (∑ U ∈ M.singles, A.cost U) ≤ q.bridgeCreditAt J := by
  rw [bridgeCreditAt,ite_eq_left (show q.relevant J ∧ q.cycles J = 0 from
    ⟨M.path.g.rel,M.path.zero⟩),← sum_fiberwise_of_maps_to
      (g:=A.far) (fun U hu => A.far_mem (U:=U) hu) A.cost]
  exact sum_le_sum fun _ hz => A.far_cap hx hz

theorem single_price (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ M.singles) :
    M.rate U ≤ ((Column.R:ℝ)-1) + ((∑ V ∈ A.inside U, q.loss V)+q.isolateMass J U)/3 +
      A.cost U := by
  have a := A.arrow hu
  have h₁ := a.face_bound (A.segment U hu) (A.outside U hu) hx
  have hl : 0 ≤ ∑ V ∈ A.inside U, q.loss V :=
    sum_nonneg fun _ h => q.loss_nn hx (q.ordinary_final
      (mem_inter.mp ((A.segment U hu).inside h)).2)
  unfold rate cost tipDebit
  refine tip_third (add_nonneg hl (isolateMass_nn hx)) (M.single_cap hx hq hu) ?_
  linarith only [h₁,A.payment U hu,surcharge_nn (x:=x) (M.tip (A.link U))]

theorem single_coarse (hx : x ∈ subtourLP n) (hq : q.Full) (hc : B.completionCap J < 1)
    (hu : U ∈ M.singles) :
    M.rate U ≤ ((Column.R:ℝ)-1) + (M.freeLoss+B.completionCap J)/3 + A.cost U := by
  have h₁ : (∑ V ∈ A.inside U, q.loss V) ≤ M.freeLoss :=
    sum_le_sum_of_subset_of_nonneg (A.inside_free hu) fun _ hv _ =>
      q.loss_nn hx (q.ordinary_final (mem_inter.mp (mem_sdiff.mp hv).1).2)
  have h₂ : q.isolateMass J U ≤ B.completionCap J :=
    isolate_star_covered hx M.path.g.rel.1 (M.sub (M.single_sub hu)) hc
  linarith only [h₁,h₂,A.single_price hx hq hu]

end Intervals

theorem three_singles (hx : x ∈ subtourLP n) (hq : q.Full)
    (hc : B.completionCap J < 1) (hs : M.singles.card ≤ 3) :
    (∑ U ∈ M.singles, M.rate U) ≤
      (M.singles.card:ℝ)*((Column.R:ℝ)-1) + M.freeLoss + B.completionCap J + q.bridgeCreditAt J := by
  obtain ⟨A⟩ := M.has_intervals
  have h := sum_le_sum (s:=M.singles) fun _ hu => A.single_coarse hx hq hc hu
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have h₁ : (M.singles.card:ℝ) ≤ 3 := by exact_mod_cast hs
  have h₂ : 0 ≤ B.completionCap J := sum_nonneg fun _ _ => q.cap_nn hx _
  linarith only [h,A.far_total hx,mul_le_mul_of_nonneg_right h₁ (add_nonneg (M.free_nn hx) h₂)]

end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.three_singles
