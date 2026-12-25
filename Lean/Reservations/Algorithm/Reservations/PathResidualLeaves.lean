import Reservations.PathResidualCase

/-!
# The unmarked three-terminal residual block
All its leaves are ordinary. The two incidence classes are exact:
the tested heavy edges are the interior links and the failed ones
are precisely those incident to terminals.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 3800000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H T : Labels q.final.card} {U V : Piece n} {S : q.PriceSeed} {B : q.BlockTrees}

theorem terminal_tip (hj : J ∈ q.cyclic) (h : Forest H (q.heavyPool J))
    (t : Forest H (q.blockEdges J)) (hu : U ∈ q.terminals J)
    (hf : H \ q.insideLinks J ⊆ H \ q.trialEdges H J) :
    2 ≤ q.valence H U := by
  obtain ⟨hu,ho⟩ := mem_sdiff.mp hu
  obtain ⟨e,he⟩ := card_pos.mp (q.tree_positive hj t hu)
  obtain ⟨hv,ha⟩ := mem_filter.mp he
  have hi : e ∉ q.insideLinks J := by
    intro hs
    apply ho
    induction e using Sym2.ind with
    | _ i j =>
      change U ∈ s(q.U i,q.U j) at ha
      rcases Sym2.mem_iff.mp ha with rfl|rfl
      · exact (mem_inter.mp (q.inside_end hs).1).2
      exact (mem_inter.mp (q.inside_end hs).2).2
  obtain ⟨W,_,hw⟩ := mem_biUnion.mp (q.missed_flags hj h t Subset.rfl (hf
    (mem_sdiff.mpr ⟨hv,hi⟩)))
  unfold flags at hw
  split at hw
  next hh =>
    have hn : W ∉ q.ordinary := hh.2.resolve_right (lt_irrefl _)
    have hs := (mem_filter.mp hw).2
    obtain ⟨V,_,ha',he'⟩ := q.linksAt_other t.sub he
    rw [he'] at hs
    rcases Sym2.mem_iff.mp hs with rfl|rfl
    · exact hh.1
    exact (hn ((q.basis_touches h ha').resolve_left ho)).elim
  exact (notMem_empty _ hw).elim

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree)
include A

theorem unmarked_tree (h : P.ResidualCase J) (ht : (q.terminals J).card = 3) :
    q.portion P.tree J = B.heavy J := by
  have hj := h.focused.rel
  have hb := (mem_filter.mp hj.1).1
  have hk := B.fixed_on A.extendsFixed hb
  have hp := q.completion_count hj.1 (B.basis _ hb) (q.portion_forest A.tree hb) hk
  obtain ⟨h₁,h₂,_⟩ := h.focused.three ht
  exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))) hk

theorem unmarked_edges (hx : x ∈ subtourLP n) (hq : q.Full)
    (h : P.ResidualCase J) (ht : (q.terminals J).card = 3) (hm : (q.marked J).card = 0) :
    B.heavy J \ q.trialEdges (q.portion P.tree J) J = B.heavy J \ q.insideLinks J ∧
      q.trialEdges (q.portion P.tree J) J = q.insideLinks J := by
  have hj := h.focused.rel
  have hb := (mem_filter.mp hj.1).1
  obtain ⟨h₁,h₂,h₃⟩ := h.focused.three ht
  have he : P.failures J = q.cycles J + 4 := by unfold ThreeCases at h₃;omega
  have hi := P.inner_le_completions hj A
  have ht' := P.unmarked_tree A h ht
  rw [ht',Finset.sdiff_self,card_empty] at hi
  have hi' : P.innerFailures J = 0 := by omega
  have hd := P.dense_eq hx hq hj A
  have hf := P.order.priority hx hq J hb
  have eq : B.heavy J \ q.trialEdges (q.portion P.tree J) J =
      q.denseEdges (B.heavy J) (q.portion P.tree J) J := by
    refine eq_of_subset_of_card_le (fun _ he =>
      mem_filter.mpr ⟨(mem_sdiff.mp he).1,.inr (mem_sdiff.mp he).2⟩) ?_
    change P.dense J ≤ P.failures J
    omega
  have hsub : q.insideLinks J ⊆ q.trialEdges (q.portion P.tree J) J := by
    have hv := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hi')
    exact fun _ he => hv (mem_inter.mpr ⟨q.no_internal_cycle hj hf he,he⟩)
  have hsub' : q.trialEdges (q.portion P.tree J) J ⊆ q.insideLinks J := by
    intro e he
    by_contra hn
    have hh : e ∈ B.heavy J := by rw [← ht'];exact (mem_filter.mp he).1
    have hd' : e ∈ q.denseEdges (B.heavy J) (q.portion P.tree J) J :=
      mem_filter.mpr ⟨hh,.inl hn⟩
    rw [← eq] at hd'
    exact (mem_sdiff.mp hd').2 he
  have hh := Subset.antisymm hsub' hsub
  exact ⟨by rw [hh],hh⟩

theorem unmarked_nonleaf (hx : x ∈ subtourLP n) (hq : q.Full)
    (h : P.ResidualCase J) (ht : (q.terminals J).card = 3) (hm : (q.marked J).card = 0)
    (hu : U ∈ q.terminals J) : 2 ≤ q.valence (q.portion P.tree J) U := by
  have hj := h.focused.rel
  have hb := (mem_filter.mp hj.1).1
  have hf := (P.unmarked_edges A hx hq h ht hm).1
  have hv := q.portion_forest A.tree hb
  rw [P.unmarked_tree A h ht] at hf hv ⊢
  exact terminal_tip hj.1 (B.basis _ hb) hv hu hf.ge

theorem unmarked_degrees (hx : x ∈ subtourLP n) (hq : q.Full)
    (h : P.ResidualCase J) (ht : (q.terminals J).card = 3) (hm : (q.marked J).card = 0)
    (hu : U ∈ q.terminals J) :
    2 ≤ q.valence (q.portion P.tree J) U ∧ q.valence (q.portion P.tree J) U ≤ q.cycles J := by
  refine ⟨P.unmarked_nonleaf A hx hq h ht hm hu,?_⟩
  have hj := h.focused.rel
  have hb := (mem_filter.mp hj.1).1
  have hh := P.order.priority hx hq J hb
  have ht' := P.unmarked_tree A h ht
  have hv := q.valence_sum (q.portion_forest A.tree hb).sub
  rw [← sum_inter_add_sum_sdiff _ q.ordinary,← terminals,ht'] at hv
  have hi := q.pool_incidence hh.1.sub
  have hc := q.cycles_eq hj hh.1
  have hpool := q.pool_count hj
  have he := q.inside_count hj.1 hh
  have hs := q.rank_excess hj hh.1 (q.portion_forest A.tree hb) (B.fixed_on A.extendsFixed hb)
  rw [ht',Finset.sdiff_self,card_empty] at hs
  have hlo := sum_le_sum (s:=(q.terminals J).erase U) (fun V hv =>
    P.unmarked_nonleaf A hx hq h ht hm (mem_erase.mp hv).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hu,ht,ht'] at hlo
  have hr := add_sum_erase (q.terminals J) (q.valence (B.heavy J)) hu
  rw [ht']
  omega

theorem unmarked_leaf_paid (G : Edges n) (hx : x ∈ subtourLP n) (hq : q.Full)
    (hS : S.Ordinary) (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (ht : (q.terminals J).card = 3) (hm : (q.marked J).card = 0)
    (hu : U ∈ q.terminals J) (hleaf : q.valence (q.portion P.tree J) U = 1) :
    P.localGap A G J ≤ 0 := by
  by_contra! h
  have hh := P.unmarked_nonleaf A hx hq (P.residualCase_of_pos A G hx hq hS hf hsat hp hj h)
    ht hm hu
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.unmarked_nonleaf
#print axioms Reservations.Bands.Region.Schedule.PriceRun.unmarked_degrees
#print axioms Reservations.Bands.Region.Schedule.PriceRun.unmarked_leaf_paid
