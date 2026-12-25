import Reservations.CloudCyclePrice
import Reservations.CloudAcyclicVisible

/-!
# Main contacts in heavy components containing only live strings

Bounding all main contacts as ordinary overestimates the number of
referrals. A terminal main contact contributes at most one new referral
to the degree-excess count and none to the full incidence count.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W Z : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

def mainTerminals (q : Schedule R R.children) (H T : Labels q.final.card) (J) :=
  ((q.mainEndsJ H T J).image Prod.fst) ∩ q.terminals J

namespace BranchForest
variable (b : q.BranchForest H T J)
include b

theorem main_referrals_at (hv : V ∈ J) :
    (q.referralsAt H T J V).card + (if V ∈ q.terminals J \ q.isolates J then 2 else 0) +
        (if V ∈ q.mainTerminals H T J then 1 else 0) ≤
      (if V ∈ (q.mainEndsJ H T J).image Prod.fst then 2 else 0) +
        (if V ∈ q.terminals J then 2*q.valence H V else 0) := by
  by_cases hm : V ∈ q.mainTerminals H T J
  · obtain ⟨hs,ht⟩ := mem_inter.mp hm
    have vn : V ∉ q.isolates J := by
      obtain ⟨⟨U,W⟩,hw,rfl⟩ := mem_image.mp hs
      exact (mem_sdiff.mp (q.mainContact_of_mainEnds hw).1).2
    have hd : 1 ≤ q.valence H V := positive_off_isolate b.rel b.base hv vn
    have sub : q.referralsAt H T J V ⊆ q.linksAt H V := by
      rw [referralsAt]
      split
      · exact Subset.rfl
      exact empty_subset _
    have cap : (q.referralsAt H T J V).card ≤ q.valence H V := card_le_card sub
    rw [ite_eq_left hm,ite_eq_left hs,ite_eq_left ht]
    split <;> omega
  rw [ite_eq_right hm,add_zero]
  exact b.referrals_at hv

theorem main_all_at (hv : V ∈ J) :
    (q.referralsAt H T J V).card + (if V ∈ q.mainTerminals H T J then 2 else 0) ≤
      (if V ∈ (q.mainEndsJ H T J).image Prod.fst then 2 else 0) +
        (if V ∈ q.terminals J then q.valence H V else 0) := by
  by_cases hm : V ∈ q.mainTerminals H T J
  · obtain ⟨hs,ht⟩ := mem_inter.mp hm
    have sub : q.referralsAt H T J V ⊆ q.linksAt H V := by
      rw [referralsAt]
      split
      · exact Subset.rfl
      exact empty_subset _
    have cap : (q.referralsAt H T J V).card ≤ q.valence H V := card_le_card sub
    rw [ite_eq_left hm,ite_eq_left hs,ite_eq_left ht]
    omega
  rw [ite_eq_right hm,add_zero]
  exact b.terminal_referrals_at hv

theorem main_referrals :
    (q.referrals H T J).card + (q.mainTerminals H T J).card ≤
      2*((q.terminals J).card-(q.isolates J).card-2*(q.heavyClasses H J).card) +
        4*((q.heavyClasses H J).card-1) + 2*q.cycles J ∧
    (q.referrals H T J).card + 2*(q.mainTerminals H T J).card ≤
      2*((q.terminals J).card-(q.isolates J).card-2*(q.heavyClasses H J).card) +
        4*((q.heavyClasses H J).card-1) + 2*(q.heavyClasses H J).card + q.cycles J := by
  let D := q.terminals J \ q.isolates J
  let E := (q.mainEndsJ H T J).image Prod.fst
  have ds : D ⊆ J := sdiff_subset.trans (q.terminal_sub J)
  have es : E ⊆ J := by
    intro V hv
    obtain ⟨⟨U,W⟩,hw,rfl⟩ := mem_image.mp hv
    exact (mem_sdiff.mp (q.mainContact_of_mainEnds hw).1).1
  have ms : q.mainTerminals H T J ⊆ J := inter_subset_left.trans es
  have f (I : Finset (Piece n)) (hi : I ⊆ J) (r : ℕ) :
      (∑ V ∈ J, if V ∈ I then r else 0) = I.card*r := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hi,sum_const,smul_eq_mul]
  have h := sum_le_sum (s:=J) fun V hv => b.main_referrals_at (V:=V) hv
  have a := sum_le_sum (s:=J) fun V hv => b.main_all_at (V:=V) hv
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,f D ds,f E es,f _ ms,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr (q.terminal_sub J),← mul_sum] at h
  rw [sum_add_distrib,sum_add_distrib,f E es,f _ ms,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr (q.terminal_sub J)] at a
  have hh := card_biUnion_le (s:=J) (t:=q.referralsAt H T J)
  have e : E.card ≤ 2*((q.heavyClasses H J).card-1) := card_image_le.trans
    (mainEnds_le b.keeps b.rel.1 b.base b.tree (q.classes_positive b.rel.2.1 H))
  have dn : D.card + (q.isolates J).card = (q.terminals J).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have := b.terminal_count
  unfold referrals
  constructor <;> omega

end BranchForest

namespace BranchBatch
variable (M : q.BranchBatch H T J) (C : q.CycleSet J)
theorem main_visible :
    M.visibleStops.card + 2*(C.liveStrings H).card + 2*(q.mainTerminals H T J).card ≤
      2*((q.terminals J).card-(q.isolates J).card-2*(q.heavyClasses H J).card) +
        4*((q.heavyClasses H J).card-1) + 2*(q.heavyClasses H J).card := by
  obtain ⟨P,hp⟩ := M.path.rel.2.1
  obtain ⟨i,_⟩ := q.U_onto (q.ordinary_final (mem_inter.mp hp).2)
  let _ : Nonempty (Label q.final.card) := ⟨s(i,i)⟩
  choose! key good loc using fun U (hu : U ∈ M.visibleStops) => (mem_filter.mp hu).2
  let E := (q.mainEndsJ H T J).image Prod.fst ∩ q.ordinary
  let D := q.unbroken H J \ C.liveStrings H
  have cnt : M.visibleStops.card ≤
      (E.biUnion (q.linksAt H) ∪ D.biUnion (q.rimLinks J)).card := by
    refine card_le_card_of_injOn key (fun U hu => M.exit_link C (good U hu) (loc U hu)) ?_
    intro U hu V hv eq
    exact M.exit_unique (loc U hu) (eq ▸ loc V hv)
  have splitEnds : E.card + (q.mainTerminals H T J).card ≤ ((q.mainEndsJ H T J).image Prod.fst).card := by
    have dis : Disjoint E (q.mainTerminals H T J) :=
      disjoint_left.mpr fun _ hv ht => (mem_sdiff.mp (mem_inter.mp ht).2).2 (mem_inter.mp hv).2
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset inter_subset_left inter_subset_left)
  have hm : E.card + (q.mainTerminals H T J).card ≤ 2*((q.heavyClasses H J).card-1) :=
    splitEnds.trans (card_image_le.trans
      (BranchForest.mainEnds_le M.path.keeps M.path.rel.1 M.path.base M.path.tree
        (q.classes_positive M.path.rel.2.1 H)))
  have top (V) (hv : V ∈ E) : (q.linksAt H V).card ≤ 2 := by
    obtain ⟨hv,vo⟩ := mem_inter.mp hv
    obtain ⟨⟨U,W⟩,hw,rfl⟩ := mem_image.mp hv
    exact q.ordinary_small M.path.rel.1 M.path.base
      (mem_sdiff.mp (q.mainContact_of_mainEnds hw).1).1 vo
  have bottom (I) (hi : I ∈ D) : (q.rimLinks J I).card ≤ 2 :=
    q.rim_count M.path.rel (q.unbroken_mem.mp (mem_sdiff.mp hi).1).1
  have top' := (card_biUnion_le (s:=E) (t:=q.linksAt H)).trans (sum_le_sum top)
  have bot' := (card_biUnion_le (s:=D) (t:=q.rimLinks J)).trans (sum_le_sum bottom)
  rw [sum_const,smul_eq_mul] at top' bot'
  have cap := cnt.trans (card_union_le _ _)
  have split : D.card + (C.liveStrings H).card = (q.unbroken H J).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [q.unbroken_count M.path.rel M.path.base M.path.tree M.path.keeps] at split
  omega

theorem exceptions_le :
    (∑ U ∈ M.owners, (M.exceptional U).card) ≤ (q.referrals H T J).card := by
  have hd : (M.owners : Set (Piece n)).PairwiseDisjoint M.exceptional := by
    intro U _ V _ ne
    exact disjoint_left.mpr fun e he he' => ne
      ((mem_filter.mp (mem_filter.mp he).1).2.symm.trans (mem_filter.mp (mem_filter.mp he').1).2)
  rw [← card_biUnion hd]
  apply card_le_card
  intro e he
  obtain ⟨U,_,h⟩ := mem_biUnion.mp he
  exact (M.assigned (mem_filter.mp h).1).referred (mem_filter.mp h).2

theorem stop_count :
    let a := (q.spare H J:ℝ)
    let k := ((q.heavyClasses H J).card:ℝ)
    let z := (q.cycles J:ℝ)
    let y := ((q.mainTerminals H T J).card:ℝ)
    let L := ((C.liveStrings H).card:ℝ)
    M.stopPrice ≤ 0.54039*a + 1.08078*(k-1) + 0.0191 +
      0.20812*min (2*z-y) (2*k+z-2*y) +
      0.0573*min (2*z-y) (2*k-2*L-2*y) := by
  have ht := q.classes_bound M.path.rel.1 M.path.base (q.relevant_two M.path.rel)
  have hk := q.classes_positive M.path.rel.2.1 H
  have first := (Nat.cast_le (α:=ℝ)).mpr M.path.main_referrals.1
  have second := (Nat.cast_le (α:=ℝ)).mpr M.path.main_referrals.2
  have last := (Nat.cast_le (α:=ℝ)).mpr (M.main_visible C)
  have stop := (Nat.cast_le (α:=ℝ)).mpr M.visible_count
  have miss := (Nat.cast_le (α:=ℝ)).mpr M.exceptions_le
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hk,
    Nat.cast_sub (by omega : 2*(q.heavyClasses H J).card ≤
      (q.terminals J).card-(q.isolates J).card),
    Nat.cast_sub (by omega : (q.isolates J).card ≤ (q.terminals J).card)] at first second last
  rw [Nat.cast_sum] at miss
  dsimp only
  rw [stopPrice,twoTerminals,card_sdiff_of_subset
    (show q.isolates J ⊆ q.terminals J from filter_subset _ _),Nat.cast_sub (by omega)]
  unfold spare
  push_cast at first second last ⊢
  simp only [min_def]
  split_ifs <;> linarith only [first,second,last,stop,miss]

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.stop_count
