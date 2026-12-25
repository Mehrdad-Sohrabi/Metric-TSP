import Reservations.CloudCycleSupport
import Reservations.PathTodayLivePressure
import Reservations.PathAdvanceCycleLoose

/-!
# Restricting the repriced heavy basis to its cycle interior

A heavy edge is in the selected pool exactly when its ordinary owner is
in the interior. A change of heavy basis preserves every edge outside
the pool. Thus we may use the branch assignments on the complement and
retain the stronger exchange estimate on the cycle interior.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H T F : Labels q.final.card} {e : Label q.final.card} {U V : Piece n}

namespace CycleSet
variable (C : q.CycleSet J)

theorem assigned_iff (he : e ∈ q.heavyPool J) (eq : Sym2.map q.U e = s(U,V))
    (ho : U ∈ q.ordinary) (hv : V ∈ usable R.graph J U) :
    U ∈ C.interior ↔ e ∈ C.pool := by
  constructor
  · intro hu
    have hit : V ∈ J.filter ((q.indexed C.pool).Adj U) := by rw [C.full hu];exact hv
    obtain ⟨i,j,hi,hj,h⟩ := (mem_filter.mp hit).2
    have same : e = s(i,j) := Sym2.map.injective q.U_inj (by rw [eq,← hi,← hj];rfl)
    exact same.symm ▸ (edgeGraph_adj.mp h).1
  intro h
  refine mem_inter.mpr ⟨?_,ho⟩
  have here : e ∈ q.linksAt C.pool U := mem_filter.mpr ⟨h,by rw [eq];simp⟩
  obtain ⟨_,_,adj,_⟩ := q.linksAt_other C.in_block here
  exact (q.vertices_of_adj C.in_block adj).1

theorem unchanged (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J)) (hf : Forest F (q.heavyPool J)) :
    H \ C.pool = F \ C.pool := by
  have eq : ∀ {K : Labels q.final.card}, Forest K (q.heavyPool J) →
      K \ C.pool = q.heavyPool J \ C.pool := by
    intro K hk
    refine Subset.antisymm (sdiff_subset_sdiff hk.sub Subset.rfl) ?_
    intro e he
    obtain ⟨he,no⟩ := mem_sdiff.mp he
    refine mem_sdiff.mpr ⟨?_,no⟩
    by_contra miss
    have member : e ∈ C.pool \ K := by
      rw [(C.restriction hj hk).2]
      exact mem_sdiff.mpr ⟨he,miss⟩
    exact no (mem_sdiff.mp member).1
  exact (eq hh).trans (eq hf).symm

end CycleSet

namespace HeavyDirections
variable (D : q.HeavyDirections J H T) (C : q.CycleSet J)

theorem sum_cycle_held (hh : H ⊆ q.heavyPool J) (f : Piece n → Piece n → ℝ) :
    (∑ U ∈ C.interior, ∑ V ∈ D.held U, f U V) =
      ∑ e ∈ H ∩ C.pool, f (D.owner e) (D.peer e) := by
  have h := D.sum_held (fun U V => if U ∈ C.interior then f U V else 0)
  have part (U) :
      (∑ V ∈ D.held U, if U ∈ C.interior then f U V else 0) =
      if U ∈ C.interior then (∑ V ∈ D.held U, f U V) else 0 := by
    by_cases hu : U ∈ C.interior <;> simp [hu]
  have eq : (H.filter fun e => D.owner e ∈ C.interior) = H ∩ C.pool := by
    ext e
    rw [mem_filter,mem_inter]
    refine and_congr_right fun he => ?_
    exact C.assigned_iff (hh he) (D.actual e he) (mem_inter.mp (D.ordinary e he)).2
      (D.usable_end e he)
  simp_rw [part] at h
  rwa [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr C.in_subset,← sum_filter,eq] at h

theorem cycle_deficit (hh : H ⊆ q.heavyPool J) :
    (∑ U ∈ C.interior, testMass x U (D.held U)) = ∑ e ∈ H ∩ C.pool, (1-q.cap e) := by
  refine (D.sum_cycle_held C hh (face x)).trans (sum_congr rfl fun e he => ?_)
  rw [cap,q.oriented_mass (D.actual e (mem_inter.mp he).1)]
  rfl

theorem sum_cycle_tested (hh : H ⊆ q.heavyPool J) (hk : H ⊆ T) (hs : D.Saturated)
    (f : Piece n → Piece n → ℝ) :
    (∑ U ∈ C.interior, ∑ V ∈ D.tests U, f U V) =
      ∑ e ∈ (H ∩ C.pool) ∩ q.trialEdges T J, f (D.owner e) (D.peer e) := by
  have h := D.sum_cycle_held C hh (fun U V => if V ∈ D.chosen U then f U V else 0)
  have eq : ((H ∩ C.pool).filter fun e => D.peer e ∈ D.chosen (D.owner e)) =
      (H ∩ C.pool) ∩ q.trialEdges T J := by
    ext e
    rw [mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,D.tested_edge hk (mem_inter.mp h.1).1 h.2⟩,
      fun h => ⟨h.1,hs e (mem_inter.mp h.1).1 h.2⟩⟩
  unfold tests
  simp only [← sum_filter,filter_mem_eq_inter] at h
  rwa [eq] at h

theorem cycle_tested_loss (hh : H ⊆ q.heavyPool J) (hk : H ⊆ T) (hs : D.Saturated) :
    (∑ U ∈ C.interior, testMass x U (D.tests U)) =
      ∑ e ∈ (H ∩ C.pool) ∩ q.trialEdges T J, (1-q.cap e) := by
  refine (D.sum_cycle_tested C hh hk hs (face x)).trans (sum_congr rfl fun e he => ?_)
  rw [cap,q.oriented_mass (D.actual e (mem_inter.mp (mem_inter.mp he).1).1)]
  rfl

theorem cycle_count (hh : H ⊆ q.heavyPool J) :
    (∑ U ∈ C.interior, ((D.tests U).card:ℝ)) +
    (∑ U ∈ C.interior, ((D.untested U).card:ℝ)) = (H ∩ C.pool).card := by
  have h := D.sum_cycle_held C hh (fun _ _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [← sum_add_distrib,← h]
  exact sum_congr rfl fun U _ => by rw [tests,untested,← Nat.cast_add,card_inter_add_card_sdiff]

end HeavyDirections

namespace BranchBatch
variable (M : q.BranchBatch H T J) (C : q.CycleSet J)

theorem cycle_fibers (f : Label q.final.card → ℝ) :
    (∑ U ∈ C.interior, ∑ e ∈ M.fiber U, f e) =
      ∑ e ∈ (H ∩ C.pool) \ q.trialEdges T J, f e := by
  have eq : (H ∩ C.pool) \ q.trialEdges T J =
      (H \ q.trialEdges T J).filter fun e => M.pick e ∈ C.interior := by
    ext e
    rw [mem_filter,mem_sdiff,mem_sdiff,mem_inter,and_right_comm]
    refine and_congr_right fun he => ?_
    have a := M.valid e (mem_sdiff.mpr he)
    exact (C.assigned_iff (M.path.base.sub he.1) a.labelEq (mem_inter.mp a.owner).2 a.usable_link).symm
  rw [eq,← sum_fiberwise_of_maps_to (g:=M.pick) (t:=C.interior) (fun _ he => (mem_filter.mp he).2) f]
  refine sum_congr rfl fun U hu => sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [fiber,mem_filter]
  exact ⟨fun h => ⟨⟨h.1,h.2.symm ▸ hu⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

variable {D : q.HeavyDirections J H T} {E : q.HeavyDirections J F T}

theorem cycle_count_eq (g : D.Shift E) (hs : D.Saturated) :
    (∑ U ∈ C.interior, ((E.untested U).card:ℝ)) =
      ∑ U ∈ C.interior, ((M.fiber U).card:ℝ) := by
  have eq := (C.restriction M.path.rel g.basis).1.equal_card
    (C.restriction M.path.rel M.path.base).1 (C.in_region.trans q.F_sub)
  have h := E.cycle_count C g.basis.sub
  simp only [g.same,eq] at h
  have t := D.sum_cycle_tested C M.path.base.sub M.path.keeps hs (fun _ _ => (1:ℝ))
  have f := M.cycle_fibers C (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at t f
  have count := congrArg (Nat.cast : ℕ → ℝ)
    (card_inter_add_card_sdiff (H ∩ C.pool) (q.trialEdges T J))
  rw [Nat.cast_add] at count
  linarith only [h,t,f,count]

theorem outside_deficit (g : D.Shift E) (hs : D.Saturated) :
    (∑ U ∈ (J ∩ q.ordinary) \ C.interior, testMass x U (D.tests U)) +
      (∑ U ∈ (J ∩ q.ordinary) \ C.interior, ∑ e ∈ M.fiber U, (1-q.cap e)) +
      (∑ U ∈ C.interior, testMass x U (E.held U)) = ∑ e ∈ F, (1-q.cap e) := by
  have sum := sum_fiberwise_of_maps_to (g:=M.pick)
    (fun e he => (M.valid e he).owner) (fun e => 1-q.cap e)
  rw [sum_sdiff_eq_sub C.in_subset,sum_sdiff_eq_sub C.in_subset,
    D.tested_loss M.path.keeps hs,D.cycle_tested_loss C M.path.base.sub M.path.keeps hs,
    M.cycle_fibers C,E.cycle_deficit C g.basis.sub]
  unfold fiber
  rw [sum]
  have a := sum_inter_add_sum_sdiff H (q.trialEdges T J) (fun e => 1-q.cap e)
  have b := sum_inter_add_sum_sdiff (H ∩ C.pool) (q.trialEdges T J) (fun e => 1-q.cap e)
  have c := sum_inter_add_sum_sdiff H C.pool (fun e => 1-q.cap e)
  have d := sum_inter_add_sum_sdiff F C.pool (fun e => 1-q.cap e)
  rw [C.unchanged M.path.rel M.path.base g.basis] at c
  linarith only [a,b,c,d]

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.outside_deficit
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.cycle_count_eq
