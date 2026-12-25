import Reservations.PathPriceRun

/-!
# Section 6.2, the rebate on completions at the stop

A stopped adjacency buys an interval label without tracking.
The price search charged 1+ρ+B′ and the actual interval label costs
at most 1+ρ. We retain exactly B′ per such purchase.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing SimpleGraph
open Paths.Polygon.Problem Paths.Search Paths.Graphic Paths.Global
set_option maxHeartbeats 3100000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)

def stopped := (P.tree \ B.prescribed).filter
  fun e => paperStop ≤ S.book.rate B.prescribed paperStop e

theorem priced_link (e) (he : e ∈ P.tree \ B.prescribed) :
    q.trackedCost c S.tracking R.price S.book B.prescribed paperStop e (P.labels e) +
      (if paperStop ≤ S.book.rate B.prescribed paperStop e then R.price*Bprime else 0) ≤
    R.price*(1+S.book.rate B.prescribed paperStop e+
      (if e ∈ S.book.chord ∧ S.book.rate B.prescribed paperStop e < paperStop then η*ρ else 0)) := by
  by_cases h : paperStop ≤ S.book.rate B.prescribed paperStop e
  · have hc := P.bought.fixed e he h
    have heq := le_antisymm (S.book.rate_range B.prescribed paperStop
      (rho_nn.trans paper_stop_le) (P.search.sub (mem_sdiff.mp he).1)).2 h
    rw [trackedCost,ite_eq_right (not_or.mpr ⟨(mem_sdiff.mp he).2,h.not_gt⟩),
      ite_eq_left h,ite_eq_right (fun ha => h.not_gt ha.2),heq,paperStop]
    rw [Schedule.mu_eq] at hc
    linarith only [hc]
  rw [ite_eq_right h,add_zero]
  exact P.bought.searched e he

theorem purchase :
    P.paid + R.price*(Bprime*P.stopped.card) ≤
    R.price*(P.tree.card + (∑ e ∈ B.prescribed, S.book.available x e) +
      (∑ e ∈ B.prescribed, S.book.correction x e (P.labels e)) +
      (∑ e ∈ P.tree \ B.prescribed, S.book.rate B.prescribed paperStop e) +
      P.selected*(η*ρ)) := by
  have hp := sum_le_sum P.bought.prescribed
  have hs := sum_le_sum P.priced_link
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hp
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib,
      sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_filter,sum_const,nsmul_eq_mul] at hs
  rw [paid,← sum_sdiff P.contains,stopped,selected,selectedChords]
  have hr : (P.tree.card : ℝ) = (P.tree \ B.prescribed).card + (B.prescribed.card : ℝ) := by
    exact_mod_cast (card_sdiff_add_card_eq_card P.contains).symm
  rw [hr]
  linarith only [hp,hs]

theorem search_cost (hx : x ∈ subtourLP n) :
    (∑ e ∈ P.tree \ B.prescribed, S.book.rate B.prescribed paperStop e) +
      paperStop*q.attachmentCount ≤
      paperStop*(2*q.steps.card + q.D/2 - q.bridgeCredit) +
      ∑ e ∈ q.F \ B.prescribed, Incidence.mass x q.U e * P.layers.connection e := by
  have hb : q.deficient ⊆ B.prescribed := (filter_subset _ _).trans subset_union_right
  have hh := B.prescribed_supported.trans q.prescribed_sub
  have h₀ : ∀ e ∈ B.prescribed, S.book.rate B.prescribed paperStop e = 0 :=
    fun _ he => ite_eq_left he
  have h := P.layers.cost hx (card_pos.mpr q.final_nonempty) q.U
    (fun i => (R.mem_children.mp (q.final_sub (q.U_mem i))).1.nonempty)
    (fun i j h => R.children_disjoint (q.final_sub (q.U_mem i)) (q.final_sub (q.U_mem j))
      (fun h' => h (q.U_inj h'))) (hb.trans hh) (fun _ h => h₀ _ (hb h))
    (fun _ he => (mem_filter.mp (mem_filter.mp he).1).2.1) P.search
  have hq : (∑ i, Incidence.missing x q.U q.F i) = ∑ V ∈ q.final, q.loss V := by
    simp_rw [q.missing_eq]
    exact q.reindex q.loss
  rw [hq,← q.pieces_card,q.piece_count] at h
  have free : (∑ e ∈ B.prescribed, Incidence.mass x q.U e * P.layers.connection e) = 0 := by
    refine sum_eq_zero fun e he => ?_
    rw [le_antisymm ((P.layers.bound (hh he)).trans_eq (h₀ _ he)) (P.layers.range _).1,mul_zero]
  rw [sum_sdiff_eq_sub P.contains,sum_eq_zero h₀,sum_sdiff_eq_sub hh,free,
    attachmentCount,D,← q.credit_eq,prescribedDeficit]
  linarith only [h]

end Reservations.Bands.Region.Schedule.PriceRun
