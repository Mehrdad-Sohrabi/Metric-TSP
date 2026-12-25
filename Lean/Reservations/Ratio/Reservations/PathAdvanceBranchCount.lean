import Reservations.SoftNextEndpointBudget
import Reservations.PathAdvanceBranchEnds
import Reservations.PathAdvanceBranchBatch

/-!
# Counting the exceptions on an arbitrary forest

Take all main contacts and all terminal vertices of valence at least
two. Their combined charge is at most four times the excess number
of heavy components plus twice the sum of spare terminals and cycles.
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

def referralsAt (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) (V : Piece n) :=
  if q.MainContact H T J V ∨ (V ∈ q.terminals J ∧ 2 ≤ q.valence H V) then
    q.linksAt H V
  else ∅

def referrals (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) := J.biUnion (q.referralsAt H T J)

theorem BranchArrow.referred (a : q.BranchArrow H T J e U X)
    (no : ¬q.branchEligible H T J U X) : e ∈ q.referrals H T J := by
  have he := (mem_sdiff.mp a.edge).1
  have uj := (mem_inter.mp a.owner).1
  have xj := (mem_usable.mp a.usable_link).1
  by_cases hm : q.MainContact H T J U
  · refine mem_biUnion.mpr ⟨U,uj,?_⟩
    rw [referralsAt,ite_eq_left (Or.inl hm)]
    exact mem_filter.mpr ⟨he,by rw [a.labelEq]; simp⟩
  have contact : q.MainContact H T J X ∨ (X ∈ q.terminals J ∧ 2 ≤ q.valence H X) := by
    by_contra! hn
    have tx : X ∈ q.terminals J := mem_sdiff.mpr ⟨xj,fun ho => no ⟨hm,.inl ho⟩⟩
    have d := hn.2 tx
    rw [q.neighbor_valence (a.b.base.sub.trans inter_subset_right)] at d
    apply no
    refine ⟨hm,.inr ⟨⟨tx,?_⟩,hn.1⟩⟩
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr
      (mem_filter.mpr ⟨uj,a.adj.symm⟩)) (by rw [card_singleton]; omega)).symm
  refine mem_biUnion.mpr ⟨X,xj,?_⟩
  rw [referralsAt,ite_eq_left contact]
  exact mem_filter.mpr ⟨he,by rw [a.labelEq]; simp⟩

namespace BranchForest
variable (b : q.BranchForest H T J)
include b

theorem terminal_count :
    (∑ V ∈ q.terminals J, q.valence H V) + 2*(q.isolates J).card +
      2*(q.heavyClasses H J).card = 2*(q.terminals J).card + q.cycles J := by
  have hd : Disjoint (J ∩ q.ordinary) (q.terminals J) :=
    disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hv).2 (mem_inter.mp hu).2
  have eq : (J ∩ q.ordinary) ∪ q.terminals J = J := by
    ext V
    simp only [mem_union,mem_inter,terminals,mem_sdiff]
    tauto
  have count := q.inside_count b.rel.1 b.first
  have rank := q.rank_excess b.rel b.base b.tree b.keeps
  have cycle := q.cycles_eq b.rel b.base
  have pool := q.pool_count b.rel
  have h₁ := q.valence_sum (b.base.sub.trans inter_subset_right)
  have h₂ := sum_union (f:=q.valence H) hd
  rw [eq,h₁,q.heavy_incidence b.base] at h₂
  have h₃ := q.completion_count b.rel.1 b.base b.tree b.keeps
  have h₄ := q.basis_card (mem_filter.mp b.rel.1).1 b.tree
  have h₅ := card_sdiff_add_card_eq_card b.keeps
  have co : (q.terminals J).card + (J ∩ q.ordinary).card = J.card :=
    card_sdiff_add_card_inter ..
  omega

theorem referrals_at (hv : V ∈ J) :
    (q.referralsAt H T J V).card + (if V ∈ q.terminals J \ q.isolates J then 2 else 0) ≤
      (if V ∈ (q.mainEndsJ H T J).image Prod.fst then 2 else 0) +
        (if V ∈ q.terminals J then 2*q.valence H V else 0) := by
  have main (h : q.MainContact H T J V) : V ∈ (q.mainEndsJ H T J).image Prod.fst := by
    obtain ⟨vj,W,hw,hn⟩ := h
    have wj := (q.indexed_local (sdiff_subset.trans b.tree.sub) hw).2
    exact mem_image.mpr ⟨(V,W),mem_filter.mpr ⟨directed_mem.mpr ⟨vj,wj,hw⟩,hn⟩,rfl⟩
  by_cases term : V ∈ q.terminals J
  · have low : V ∈ q.terminals J \ q.isolates J → 1 ≤ q.valence H V :=
      fun h => positive_off_isolate b.rel b.base hv (mem_sdiff.mp h).2
    rw [ite_eq_left term,referralsAt]
    split
    next bad =>
      change q.valence H V + _ ≤ _
      rcases bad with h|h
      · rw [ite_eq_left (main h)]
        split <;> omega
      have := h.2
      split_ifs <;> omega
    rw [card_empty]
    split
    next h =>
      have := low h
      omega
    omega
  have small := q.ordinary_small b.rel.1 b.base hv (by
    by_contra hn
    exact term (mem_sdiff.mpr ⟨hv,hn⟩))
  rw [ite_eq_right term,ite_eq_right (show V ∉ q.terminals J \ q.isolates J from
    fun h => term (mem_sdiff.mp h).1),referralsAt]
  split
  next h =>
    have hm := h.resolve_right (fun hh => term hh.1)
    rw [ite_eq_left (main hm)]
    exact Nat.add_le_add_right small 0
  simp

theorem referral_count :
    (q.referrals H T J).card ≤ 2*((q.terminals J).card-(q.isolates J).card-
      2*(q.heavyClasses H J).card) + 4*((q.heavyClasses H J).card-1) +
      2*q.cycles J := by
  let D := q.terminals J \ q.isolates J
  let E := (q.mainEndsJ H T J).image Prod.fst
  have ds : D ⊆ J := sdiff_subset.trans (q.terminal_sub J)
  have es : E ⊆ J := by
    intro V hv
    obtain ⟨⟨U,W⟩,hw,rfl⟩ := mem_image.mp hv
    exact (mem_sdiff.mp (q.mainContact_of_mainEnds hw).1).1
  have f (I : Finset (Piece n)) (hi : I ⊆ J) :
      (∑ V ∈ J, if V ∈ I then (2:ℕ) else 0) = I.card*2 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hi,sum_const,smul_eq_mul]
  have h := sum_le_sum (s:=J) fun V hv => b.referrals_at (V:=V) hv
  rw [sum_add_distrib,sum_add_distrib,f D ds,f E es,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr (q.terminal_sub J),← mul_sum] at h
  have hh := card_biUnion_le (s:=J) (t:=q.referralsAt H T J)
  have e : E.card ≤ 2*((q.heavyClasses H J).card-1) := card_image_le.trans
    (mainEnds_le b.keeps b.rel.1 b.base b.tree (q.classes_positive b.rel.2.1 H))
  have dn : D.card + (q.isolates J).card = (q.terminals J).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have := b.terminal_count
  unfold referrals
  omega

end BranchForest
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchForest.referral_count
