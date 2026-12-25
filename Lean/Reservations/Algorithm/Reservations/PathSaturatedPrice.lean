import Reservations.PathBlockInvoice

/-!
# Section 6.4, charging only actual failures of the test condition

A direction is chosen for every edge supporting a test, including
edges in complex blocks. The local amount beyond incidence is at most
f times the number of failures left after grouping. This works with
arbitrary valid skip assignments.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T : Labels q.final.card}
  {S : q.PriceSeed} {B : q.BlockTrees}

namespace HeavyDirections
variable (A : q.HeavyDirections J H T)

def Saturated := ∀ e ∈ H, e ∈ q.trialEdges T J → A.peer e ∈ A.chosen (A.owner e)

theorem saturate (hj : J ∈ q.cyclic) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T) :
    ∃ D : q.HeavyDirections J H T, D.Saturated := by
  choose! u v hv using fun e he => q.good_end hj (h.1.sub (x := e) he) T
  refine ⟨⟨u,v,fun e he => (hv e he).1,fun e he => (hv e he).2.1,
    fun e he => (hv e he).2.2.1,q.options T J,fun _ => Subset.rfl,?_⟩,
    fun e he => (hv e he).2.2.2⟩
  intro hn e he
  exact (hv e he).2.2.2
    ((q.all_tried hj ⟨u e,(hv e he).1⟩ hn h t keeps).2 he)

theorem missed (hs : A.Saturated) :
    (∑ U ∈ J ∩ q.ordinary, ((A.untested U).card:ℝ)) ≤ ((H \ q.trialEdges T J).card:ℝ) := by
  have h := A.sum_held (fun U V => if V ∈ A.untested U then (1:ℝ) else 0)
  have hu (U) : A.untested U ⊆ A.held U := sdiff_subset
  simp only [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hu _),sum_const,nsmul_eq_mul,
    mul_one] at h
  rw [h]
  exact Nat.cast_le.mpr (card_le_card (fun e he =>
    mem_sdiff.mpr ⟨(mem_filter.mp he).1,fun h => (mem_sdiff.mp
      (mem_filter.mp he).2).2 (hs e (mem_filter.mp he).1 h)⟩))

theorem per_untested (group main : Piece n → Finset (Piece n))
    (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    {U} (hu : U ∈ J ∩ q.ordinary) :
    A.beyond group main U + (Column.f:ℝ)*(A.grouped group U).card ≤
      (Column.f:ℝ)*(A.untested U).card := by
  have h₁ : A.assigned group main U ⊆ A.untested U := sdiff_subset.trans sdiff_subset
  have h₂ : A.pending group main U ≤ (Column.f:ℝ)*(A.assigned group main U).card :=
    max_le (mul_nonneg Incidence.paperPolicy.nonneg (Nat.cast_nonneg _))
      (A.reduced_multi hx hq hj hu h₁)
  have hc : ((A.flat group main U).card:ℝ) + (A.assigned group main U).card +
        (A.grouped group U).card = (A.untested U).card := by
    rw [← Nat.cast_add,← Nat.cast_add,flat,assigned,card_inter_add_card_sdiff,rest,grouped,
      add_comm,card_inter_add_card_sdiff]
  rw [beyond,← hc,mul_add,mul_add]
  exact add_le_add (add_le_add le_rfl h₂) le_rfl

end HeavyDirections

theorem OrientedBlock.not_tried (b : q.OrientedBlock J H T)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hs : b.dirs.Saturated) (G : Edges n) :
    (b.bill G).beyond + (Column.f:ℝ)*(b.groupEdges.card:ℝ) ≤
      (Column.f:ℝ)*((H \ q.trialEdges T J).card:ℝ) := by
  have h := sum_le_sum (s := J ∩ q.ordinary) fun _ hu =>
    b.dirs.per_untested b.group b.main hx hq hj hu
  rw [sum_add_distrib,← mul_sum,← mul_sum,b.dirs.count_groups b.group] at h
  exact h.trans (mul_le_mul_of_nonneg_left (b.dirs.missed hs) Incidence.paperPolicy.nonneg)

def RegionalDirections.Saturated (A : RegionalDirections B T) :=
  ∀ J, ∀ hj : J ∈ q.cyclic, (A.blocks J hj).dirs.Saturated

theorem PriceRun.saturated (P : PriceRun S B) (hx : x ∈ subtourLP n) (hq : q.Full) :
    ∃ A : RegionalDirections B P.tree, A.funded S.book ∧ A.Saturated ∧ (∀ J, ∀ hj : J ∈ q.cyclic, (A.blocks J hj).bypass = J) := by
  have h := P.order.priority hx hq
  have ht : Forest P.tree q.F := ⟨P.search.sub,P.search.forest,P.search.complete⟩
  have hs : B.fixed ⊆ P.tree := subset_union_left.trans P.contains
  choose b hb using fun J (hj : J ∈ q.cyclic) => HeavyDirections.saturate hj
    (h J (mem_filter.mp hj).1) (q.portion_forest ht (mem_filter.mp hj).1)
    (B.fixed_on hs (mem_filter.mp hj).1)
  refine ⟨⟨ht,hs,fun J hj => OrientedBlock.plain (b J hj) (fun _ => ∅) J⟩,?_,hb,fun _ _ => rfl⟩
  intro J hj
  exact ⟨OrientedBlock.no_groups (by
    simp [OrientedBlock.groupEdges,OrientedBlock.plain,HeavyDirections.grouped])⟩

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.saturated
