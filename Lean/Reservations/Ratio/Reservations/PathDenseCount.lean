import Reservations.PathNetMissed

/-!
# Paying all retained terminal edges before counting ordinary failures
The number of retained terminal edges increases by just one per skipped
string. A failed edge with two ordinary ends requires a new incidence at
an ordinary vertex of the extending tree.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H T : Labels q.final.card} {S : q.PriceSeed} {B : q.BlockTrees}

theorem isolated_incidence (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (∑ U ∈ q.terminals J, q.valence H U) + (q.isolates J).card ≤
      ∑ U ∈ q.terminals J, q.valence T U := by
  have h₀ : (q.isolates J).card =
      ∑ U ∈ q.terminals J, if U ∈ q.isolates J then 1 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (show q.isolates J ⊆ q.terminals J from filter_subset _ _)]
    simp
  rw [h₀,← sum_add_distrib]
  refine sum_le_sum fun U hu => ?_
  split
  next h =>
    have hz : q.valence H U = 0 := by
      rw [q.neighbor_valence (hh.sub.trans inter_subset_right),card_eq_zero]
      refine eq_empty_iff_forall_notMem.mpr fun V hv => ?_
      exact q.isolated_out hj hh.sub
        (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,V,(mem_filter.mp hv).2⟩) h
    rw [hz,zero_add]
    exact q.tree_positive hj ht (mem_sdiff.mp hu).1
  rw [add_zero]
  exact card_le_card (q.linksAt_mono hk U)

theorem ordinary_flags (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (∑ U ∈ J ∩ q.ordinary, (q.flags H T U).card) + 2*(q.isolates J).card ≤
      4*(T \ H).card := by
  have hi := isolated_incidence hj hh ht hk
  have hJ := q.valence_sum ht.sub
  have hH := q.valence_sum (hh.sub.trans inter_subset_right)
  rw [← sum_inter_add_sum_sdiff _ q.ordinary,← terminals] at hJ hH
  have hF := sum_le_sum (s:= J ∩ q.ordinary) (fun U hu => by
    have h := q.flag_valence hj hh ht hk (mem_inter.mp hu).1
    rw [ite_eq_left (mem_inter.mp hu).2] at h
    exact h)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hF
  have := card_sdiff_add_card_eq_card hk
  omega

def denseEdges (q : Schedule R R.children) (H T : Labels q.final.card) (J) :=
  H.filter fun e => e ∉ q.insideLinks J ∨ e ∉ q.trialEdges T J

theorem dense_cover (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    q.denseEdges H T J ⊆ (H \ q.insideLinks J) ∪
      (J ∩ q.ordinary).biUnion (q.flags H T) := by
  intro e he
  obtain ⟨he,h⟩ := mem_filter.mp he
  by_cases hi : e ∈ q.insideLinks J
  · obtain ⟨U,hu,hf⟩ := mem_biUnion.mp
      (q.missed_flags hj hh ht hk (mem_sdiff.mpr ⟨he,h.resolve_left (not_not.mpr hi)⟩))
    have hl : e ∈ q.linksAt H U := by
      rw [flags] at hf
      split at hf
      · exact hf
      exact (notMem_empty _ hf).elim
    have ho : U ∈ q.ordinary := by
      have h' := (mem_filter.mp hl).2
      have hi' := (mem_filter.mp hi).2
      induction e using Sym2.ind with
      | _ i j =>
        change U ∈ s(q.U i,q.U j) at h'
        rcases Sym2.mem_iff.mp h' with rfl|rfl
        · exact hi' i (Sym2.mem_mk_left i j)
        exact hi' j (Sym2.mem_mk_right i j)
    exact mem_union_right _ (mem_biUnion.mpr ⟨U,mem_inter.mpr ⟨hu,ho⟩,hf⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨he,hi⟩)

theorem dense_count (hj : q.relevant J) (hh : q.First H J)
    (ht : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (q.denseEdges H T J).card ≤ q.cycles J +
      2*((q.terminals J).card-2+(q.heavyClasses H J).card) := by
  have h₁ := (card_le_card (dense_cover hj.1 hh.1 ht hk)).trans (card_union_le _ _)
  have h₂ : ((J ∩ q.ordinary).biUnion (q.flags H T)).card ≤
      ∑ U ∈ J ∩ q.ordinary, (q.flags H T U).card := card_biUnion_le
  have h₃ := ordinary_flags hj.1 hh.1 ht hk
  have h₄ := q.completion_count hj.1 hh.1 ht hk
  have h₅ := q.inside_count hj.1 hh
  have h₆ := q.pool_count hj
  have h₇ := q.cycles_eq hj hh.1
  have h₈ := q.rank_excess hj hh.1 ht hk
  have h₉ := card_sdiff_add_card_inter H (q.insideLinks J)
  omega

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree)
def dense (J : Finset (Piece n)) :=
  (q.denseEdges (B.heavy J) (q.portion P.tree J) J).card

theorem fails_le_dense (J) : P.failures J ≤ P.dense J :=
  card_le_card fun _ he => mem_filter.mpr ⟨(mem_sdiff.mp he).1,.inr (mem_sdiff.mp he).2⟩

theorem dense_bound (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (A : RegionalDirections B P.tree) :
    (P.dense J:ℝ) ≤ (q.cycles J:ℝ) +
      2*(rankCost q J + (q.heavyClasses (B.heavy J) J).card) := by
  have hb := (mem_filter.mp hj.1).1
  have hh := P.order.priority hx hq J hb
  rw [rankCost]
  exact_mod_cast dense_count hj hh (q.portion_forest A.tree hb) (B.fixed_on A.extendsFixed hb)

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.dense_bound
