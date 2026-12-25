import Reservations.PathAdvanceTail
import Reservations.PathChordPrices

/-!
# §6.4. The price difference on the alternatives at a pendant

An adjacency may have connected before its first affordable label.
Deduct the connection price and the chord discount before collecting
this difference. In particular a terminal link does not use the
ordinary chord discount. The sums are over the original LP, once for
each actual adjacency.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Polygon.Problem Paths.Search Paths.Graphic Paths.Global
set_option maxHeartbeats 3500000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) {e : Label q.final.card}

def edgeRebate (e) := S.book.available x e -
  (Incidence.mass x q.U e * P.layers.connection e +
    Incidence.mass x q.U e * S.book.discount P.layers e)

def rebateAt (J) := ∑ e ∈ q.portion (q.F \ q.prescribedPool) J, P.edgeRebate e

def rebate := ∑ J ∈ q.blocks.blocks, P.rebateAt J

theorem edgeRebate_nn (hx : x ∈ subtourLP n) (he : e ∈ q.F) :
    0 ≤ P.edgeRebate e :=
  sub_nonneg.mpr (S.book.adjacency_discount P.layers hx he)

theorem rebateAt_nn (hx : x ∈ subtourLP n) (J) : 0 ≤ P.rebateAt J :=
  sum_nonneg fun _ he => P.edgeRebate_nn hx (mem_sdiff.mp (mem_inter.mp he).1).1

theorem rebate_nn (hx : x ∈ subtourLP n) : 0 ≤ P.rebate :=
  sum_nonneg fun _ _ => P.rebateAt_nn hx _

theorem edgeRebate_ge (hx : x ∈ subtourLP n) (he : e ∈ q.F)
    (plain : e ∉ S.book.chord) :
    Incidence.mass x q.U e *
      (S.book.rate B.prescribed paperStop e - P.layers.connection e) ≤ P.edgeRebate e := by
  rw [edgeRebate,Book.discount,ite_eq_right plain,mul_zero,add_zero,mul_sub]
  refine sub_le_sub ?_ le_rfl
  rw [← S.book.sum_mass x he,sum_mul]
  refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (hx.1 b)
  have h := S.book.rate_bound B.prescribed paperStop he hb
  rw [Book.raw,ite_eq_right plain] at h
  exact h.trans (add_le_add le_rfl (le_div_self (S.book.range _ he _ hb).2.2
    threshold_pos (threshold_gap.trans (sub_le_self _ eta_nn))))

theorem rebate_exact :
    (∑ e ∈ q.F \ B.prescribed, Incidence.mass x q.U e * P.layers.connection e) +
    P.chordSaving + (∑ e ∈ q.heavyEdges \ B.fixed, S.book.available x e) +
    (∑ e ∈ B.prescribed, S.book.available x e) + P.rebate =
      ∑ e ∈ q.F, S.book.available x e := by
  have heq : (∑ e ∈ q.F \ q.prescribedPool, Incidence.mass x q.U e * P.layers.connection e) =
      ∑ e ∈ q.F \ B.prescribed, Incidence.mass x q.U e * P.layers.connection e := by
    refine sum_subset (sdiff_subset_sdiff Subset.rfl B.prescribed_supported) ?_
    intro e he hn
    have hs : e ∈ q.prescribedPool \ B.prescribed := mem_sdiff.mpr
      ⟨by_contra (fun h => hn (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,h⟩)), (mem_sdiff.mp he).2⟩
    rw [B.omitted_eq] at hs
    rw [B.heavy_free S.book P.layers (mem_sdiff.mp hs).1,mul_zero]
  rw [rebate]
  unfold rebateAt
  rw [q.portion_sum sdiff_subset]
  unfold edgeRebate chordSaving BlockTrees.savings
  rw [sum_sub_distrib,sum_add_distrib,heq,
    sum_sdiff_eq_sub (f := S.book.available x) q.prescribed_sub,← B.omitted_eq,
    sum_sdiff_eq_sub B.prescribed_supported]
  ring

theorem alternative_rebate (hx : x ∈ subtourLP n)
    {i j k : Fin q.final.card} (he : s(i,k) ∈ q.F) (h : s(j,k) ∈ q.F)
    (plain : s(i,k) ∉ S.book.chord) (hi : (edgeGraph B.fixed).Reachable i j) :
    Incidence.mass x q.U s(i,k) *
      (S.book.rate B.prescribed paperStop s(i,k) - S.book.rate B.prescribed paperStop s(j,k)) ≤
        P.edgeRebate s(i,k) := by
  have eq : P.layers.connection s(i,k) = P.layers.connection s(j,k) := by
    refine propagate_reachable hi
      (fun u => P.layers.connection s(i,k) = P.layers.connection s(u,k)) rfl ?_
    intro u v hu huv
    have hv := (edgeGraph_adj.mp huv).1
    exact hu.trans (P.layers.contracted (B.sub (B.fixed_sub hv))
      (ite_eq_left (mem_union_left _ hv)) k)
  refine le_trans ?_ (P.edgeRebate_ge hx he plain)
  exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (eq.le.trans (P.layers.bound h)))
    (pairSum_nonneg hx.1 _ _)

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.rebate_exact
#print axioms Reservations.Bands.Region.Schedule.PriceRun.alternative_rebate
