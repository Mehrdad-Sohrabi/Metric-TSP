import Reservations.CloudAcyclicMarked
import Reservations.CloudAcyclicPoles
import Reservations.CloudAcyclicRim
import Reservations.CloudCycleStops

/-! # Terminal referrals measured on intact strings

A stop on a terminal reached by a visible open trace uses a dormant
rim. If the terminal has only one retained rim, visibility requires
a main contact. A failed referral there either uses a main contact,
a skipped string, or a live string in a class with at least three
terminals. The last possibility costs at most one unit per such string. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

def failedReferrals (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) (V : Piece n) :=
  q.referralsAt H T J V \ q.trialEdges T J

theorem referral_held (he : e ∈ q.referralsAt H T J V) :
    e ∈ q.linksAt H V ∧
      (q.MainContact H T J V ∨ (V ∈ q.terminals J ∧ 2 ≤ q.valence H V)) := by
  unfold referralsAt at he
  split at he
  next h => exact ⟨he,h⟩
  exact (notMem_empty _ he).elim

def CycleSet.unmarkedPoles (C : q.CycleSet J) (H : Labels q.final.card) :=
  C.singlePoles H ∩ (q.twoTerminals J \ q.marked J)

theorem CycleSet.unmarked_count (C : q.CycleSet J) (hj : q.relevant J) (h : q.First H J) :
    (C.unmarkedPoles H).card ≤ min (min (C.liveStrings H).card (q.largeStrings H J).card)
      (q.twoTerminals J \ q.marked J).card :=
  le_min ((card_le_card inter_subset_left).trans (C.single_count hj h))
    (card_le_card inter_subset_right)

namespace BranchBatch
variable (M : q.BranchBatch H T J) (C : q.CycleSet J)

def seenReferrals (V : Piece n) :=
  (q.referralsAt H T J V).filter fun e => ∃ U, M.Exit U e

include M in
theorem main_image (hm : q.MainContact H T J V) :
    V ∈ (q.mainEndsJ H T J).image Prod.fst := by
  obtain ⟨vj,W,vw,ok⟩ := hm
  have wj := (q.indexed_local (sdiff_subset.trans M.path.tree.sub) vw).2
  exact mem_image.mpr ⟨(V,W),mem_filter.mpr ⟨directed_mem.mpr ⟨vj,wj,vw⟩,ok⟩,rfl⟩

theorem terminal_dormant (vt : V ∈ q.terminals J) (he : e ∈ M.seenReferrals V) :
    ∃ A ∈ q.unbroken H J \ C.liveStrings H, e ∈ q.rimLinks J A := by
  obtain ⟨held,U,exit⟩ := mem_filter.mp he
  have vj := q.terminal_sub J vt
  have hit : e ∈ q.referrals H T J := mem_biUnion.mpr ⟨V,vj,held⟩
  have charge := mem_union.mp (M.exit_link C hit exit)
  apply mem_biUnion.mp
  refine charge.resolve_left ?_
  intro wrong
  obtain ⟨X,hx,ex⟩ := mem_biUnion.mp wrong
  obtain ⟨xm,xo⟩ := mem_inter.mp hx
  have main : q.MainContact H T J X := by
    obtain ⟨⟨Y,Z⟩,hy,rfl⟩ := mem_image.mp xm
    exact q.mainContact_of_mainEnds hy
  obtain ⟨Y,W,_,_,_,wo,wm,_,label⟩ := exit
  have vm := (mem_filter.mp (referral_held held).1).2
  have xm := (mem_filter.mp ex).2
  rw [label,Sym2.mem_iff] at vm xm
  rcases vm with rfl|rfl
  · rcases xm with rfl|rfl
    · exact (mem_sdiff.mp vt).2 xo
    exact wm main
  exact (mem_sdiff.mp vt).2 wo

include C in
theorem seen_sub (vt : V ∈ q.terminals J) :
    M.seenReferrals V ⊆ q.linksAt (q.retainedRims H J) V := by
  intro e he
  obtain ⟨A,ha,rim⟩ := M.terminal_dormant C vt he
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨A,(mem_sdiff.mp ha).1,rim⟩,
    (mem_filter.mp (referral_held (mem_filter.mp he).1).1).2⟩

include C in
theorem seen_zero (vt : V ∈ q.terminals J) (main : ¬q.MainContact H T J V)
    (low : q.valence (q.retainedRims H J) V ≤ 1) :
    (M.seenReferrals V).card = 0 := by
  refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun e he => ?_)
  have high := ((referral_held (mem_filter.mp he).1).2.resolve_left main).2
  have active := C.live_of_low_rims M.path.rel M.path.base vt low high
  obtain ⟨A,ha,rim⟩ := M.terminal_dormant C vt he
  obtain ⟨B,hb,endV⟩ := C.live_at_terminal M.path.rel M.path.first active vt
  have ub := (mem_filter.mp hb).1
  obtain ⟨p,hp,rp⟩ := q.whole_rim_end M.path.rel.1 M.path.base ub endV
  have eq := card_le_one.mp low e (M.seen_sub C vt he) p hp
  have aa := (q.unbroken_mem.mp (mem_sdiff.mp ha).1).1
  have bb := (q.unbroken_mem.mp ub).1
  have ne : A ≠ B := fun h => (mem_sdiff.mp ha).2 (h.symm ▸ hb)
  exact disjoint_left.mp (q.stringEdges_disjoint M.path.rel.1 aa bb ne)
    (mem_sdiff.mp rim).1 (eq.symm ▸ (mem_sdiff.mp rp).1)

include M in
theorem failure_credit (ht : 3 ≤ (q.terminals J).card) (vi : V ∈ q.terminals J \ q.isolates J)
    (main : ¬q.MainContact H T J V) (low : q.valence (q.retainedRims H J) V ≤ 1)
    (one : 1 ≤ q.valence H V) (notSingle : V ∉ C.unmarkedPoles H) :
    (q.failedReferrals H T J V).card + 1 ≤ q.valence H V := by
  have vt := (mem_sdiff.mp vi).1
  rcases (q.failedReferrals H T J V).eq_empty_or_nonempty with zero|pos
  · rw [zero,card_empty]
    exact one
  obtain ⟨p,hp⟩ := pos
  have high := ((referral_held (mem_sdiff.mp hp).1).2.resolve_left main).2
  have active := C.live_of_low_rims M.path.rel M.path.base vt low high
  obtain ⟨A,ha,endV⟩ := C.live_at_terminal M.path.rel M.path.first active vt
  have credit : (q.linksAt H V ∩ q.trialEdges T J).Nonempty := by
    by_cases marked : V ∈ q.marked J
    · exact M.path.marked_rim_trial ha endV marked main low
    have small : A ∉ q.largeStrings H J := fun h =>
      notSingle (mem_inter.mpr ⟨mem_filter.mpr ⟨vt,low,A,mem_inter.mpr ⟨ha,h⟩,endV⟩,
        mem_sdiff.mpr ⟨vi,marked⟩⟩)
    exact M.path.live_rim_trial ht ha small endV
  obtain ⟨e,he⟩ := credit
  refine card_lt_card ⟨fun _ h => (referral_held (mem_sdiff.mp h).1).1,?_⟩
  exact fun sub => (mem_sdiff.mp (sub (mem_inter.mp he).1)).2 (mem_inter.mp he).2

include C in
theorem visible_at (vj : V ∈ J) :
    (M.seenReferrals V).card + (if V ∈ q.terminals J \ q.isolates J then 2 else 0) +
      (if V ∈ q.mainTerminals H T J then 1 else 0) ≤
    (if V ∈ (q.mainEndsJ H T J).image Prod.fst then 2 else 0) +
      (if V ∈ q.terminals J then 2*q.valence (q.retainedRims H J) V else 0) := by
  by_cases vt : V ∈ q.terminals J
  swap
  · have h := M.path.main_referrals_at (V:=V) vj
    have sub : (M.seenReferrals V).card ≤ (q.referralsAt H T J V).card :=
      card_le_card (filter_subset _ _)
    rw [ite_eq_right vt] at h ⊢
    omega
  rw [ite_eq_left vt]
  have lim : (M.seenReferrals V).card ≤ q.valence (q.retainedRims H J) V :=
    card_le_card (M.seen_sub C vt)
  by_cases vi : V ∈ q.terminals J \ q.isolates J
  swap
  · rw [ite_eq_right vi]
    have sub : V ∈ q.mainTerminals H T J → V ∈ (q.mainEndsJ H T J).image Prod.fst :=
      fun h => (mem_inter.mp h).1
    by_cases main : V ∈ q.mainTerminals H T J
    · rw [ite_eq_left main,ite_eq_left (sub main)]
      omega
    rw [ite_eq_right main]
    split_ifs <;> omega
  have pos := C.whole_rim_pos M.path.rel M.path.first vi
  rw [ite_eq_left vi]
  by_cases vm : V ∈ (q.mainEndsJ H T J).image Prod.fst
  · rw [ite_eq_left vm]
    split <;> omega
  rw [ite_eq_right vm,ite_eq_right (show V ∉ q.mainTerminals H T J from
    fun h => vm (mem_inter.mp h).1)]
  by_cases low : q.valence (q.retainedRims H J) V ≤ 1
  · have zero := M.seen_zero C vt (fun h => vm (M.main_image h)) low
    omega
  omega

include M in
theorem failed_at (ht : 3 ≤ (q.terminals J).card) (vj : V ∈ J) :
    (q.failedReferrals H T J V).card + (if V ∈ q.terminals J \ q.isolates J then 2 else 0) +
      (if V ∈ q.mainTerminals H T J then 1 else 0) ≤
    (if V ∈ (q.mainEndsJ H T J).image Prod.fst then 2 else 0) +
      (if V ∈ q.terminals J then q.valence H V + q.valence (q.retainedRims H J) V else 0) +
      (if V ∈ C.unmarkedPoles H then 1 else 0) := by
  by_cases vt : V ∈ q.terminals J
  swap
  · have h := M.path.main_referrals_at (V:=V) vj
    have sub : (q.failedReferrals H T J V).card ≤ (q.referralsAt H T J V).card :=
      card_le_card sdiff_subset
    rw [ite_eq_right vt] at h ⊢
    omega
  rw [ite_eq_left vt]
  have lim : (q.failedReferrals H T J V).card ≤ q.valence H V :=
    card_le_card fun _ h => (referral_held (mem_sdiff.mp h).1).1
  by_cases vi : V ∈ q.terminals J \ q.isolates J
  swap
  · rw [ite_eq_right vi]
    have sub : V ∈ q.mainTerminals H T J → V ∈ (q.mainEndsJ H T J).image Prod.fst :=
      fun h => (mem_inter.mp h).1
    by_cases main : V ∈ q.mainTerminals H T J
    · rw [ite_eq_left main,ite_eq_left (sub main)]
      split_ifs <;> omega
    rw [ite_eq_right main]
    split_ifs <;> omega
  have pos := C.whole_rim_pos M.path.rel M.path.first vi
  rw [ite_eq_left vi]
  by_cases vm : V ∈ (q.mainEndsJ H T J).image Prod.fst
  · rw [ite_eq_left vm]
    split_ifs <;> omega
  rw [ite_eq_right vm,ite_eq_right (show V ∉ q.mainTerminals H T J from
    fun h => vm (mem_inter.mp h).1)]
  have hn := positive_off_isolate M.path.rel M.path.base vj (mem_sdiff.mp vi).2
  by_cases low : q.valence (q.retainedRims H J) V ≤ 1
  · by_cases bad : V ∈ C.unmarkedPoles H
    · rw [ite_eq_left bad]
      omega
    have strict := M.failure_credit C ht vi (fun h => vm (M.main_image h)) low hn bad
    omega
  omega

theorem visible_seen :
    M.visibleStops.card ≤ ∑ V ∈ J, (M.seenReferrals V).card := by
  obtain ⟨P,hp⟩ := M.path.rel.2.1
  obtain ⟨i,_⟩ := q.U_onto (q.ordinary_final (mem_inter.mp hp).2)
  let _ : Nonempty (Label q.final.card) := ⟨s(i,i)⟩
  choose! key good loc using fun U (hu : U ∈ M.visibleStops) => (mem_filter.mp hu).2
  refine le_trans ?_ (card_biUnion_le (s:=J) (t:=M.seenReferrals))
  refine card_le_card_of_injOn key ?_ ?_
  · intro U hu
    obtain ⟨V,hv,hit⟩ := mem_biUnion.mp (good U hu)
    exact mem_biUnion.mpr ⟨V,hv,mem_filter.mpr ⟨hit,U,loc U hu⟩⟩
  intro U hu V hv eq
  exact M.exit_unique (loc U hu) (eq ▸ loc V hv)

theorem exceptions_failed :
    (∑ U ∈ M.owners, (M.exceptional U).card) ≤ ∑ V ∈ J, (q.failedReferrals H T J V).card := by
  have hd : (M.owners : Set (Piece n)).PairwiseDisjoint M.exceptional := by
    intro U _ V _ ne
    exact disjoint_left.mpr fun e he he' => ne
      ((mem_filter.mp (mem_filter.mp he).1).2.symm.trans (mem_filter.mp (mem_filter.mp he').1).2)
  rw [← card_biUnion hd]
  refine (card_le_card ?_).trans (card_biUnion_le (s:=J) (t:=q.failedReferrals H T J))
  intro e he
  obtain ⟨U,_,h⟩ := mem_biUnion.mp he
  have a := M.assigned (mem_filter.mp h).1
  obtain ⟨V,hv,ref⟩ := mem_biUnion.mp (a.referred (mem_filter.mp h).2)
  exact mem_biUnion.mpr ⟨V,hv,mem_sdiff.mpr ⟨ref,(mem_sdiff.mp a.edge).2⟩⟩

theorem refined_counts (ht : 3 ≤ (q.terminals J).card) :
    (∑ U ∈ M.owners, (M.exceptional U).card) + (q.mainTerminals H T J).card ≤
      2*((q.terminals J).card-(q.isolates J).card-2*(q.heavyClasses H J).card) +
        4*((q.heavyClasses H J).card-1) + q.cycles J +
        min (min (C.liveStrings H).card (q.largeStrings H J).card) (q.twoTerminals J \ q.marked J).card ∧
    M.visibleStops.card + (q.mainTerminals H T J).card ≤
      2*((q.terminals J).card-(q.isolates J).card-2*(q.heavyClasses H J).card) +
        4*((q.heavyClasses H J).card-1) := by
  let D := q.terminals J \ q.isolates J
  let E := (q.mainEndsJ H T J).image Prod.fst
  have ds : D ⊆ J := sdiff_subset.trans (q.terminal_sub J)
  have es : E ⊆ J := by
    intro V hv
    obtain ⟨⟨U,W⟩,hw,rfl⟩ := mem_image.mp hv
    exact (mem_sdiff.mp (q.mainContact_of_mainEnds hw).1).1
  have ms : q.mainTerminals H T J ⊆ J := inter_subset_left.trans es
  have ss : C.unmarkedPoles H ⊆ J := inter_subset_right.trans (sdiff_subset.trans ds)
  have f (I : Finset (Piece n)) (hi : I ⊆ J) (n : ℕ) :
      (∑ V ∈ J, if V ∈ I then n else 0) = I.card*n := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hi,sum_const,smul_eq_mul]
  have vis := sum_le_sum (s:=J) fun V hv => M.visible_at C (V:=V) hv
  have exc := sum_le_sum (s:=J) fun V hv => M.failed_at C ht (V:=V) hv
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,f D ds,f _ ms,f E es,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr (q.terminal_sub J),← mul_sum] at vis
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    f D ds,f _ ms,f E es,f _ ss,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (q.terminal_sub J),sum_add_distrib] at exc
  have cap : E.card ≤ 2*((q.heavyClasses H J).card-1) := card_image_le.trans
    (BranchForest.mainEnds_le M.path.keeps M.path.rel.1 M.path.base M.path.tree
      (q.classes_positive M.path.rel.2.1 H))
  have dn : D.card + (q.isolates J).card = (q.terminals J).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have whole := q.whole_rim_sum M.path.rel M.path.base
  rw [q.unbroken_count M.path.rel M.path.base M.path.tree M.path.keeps] at whole
  have := M.path.terminal_count
  have := q.classes_bound M.path.rel.1 M.path.base (q.relevant_two M.path.rel)
  have := C.unmarked_count M.path.rel M.path.first
  have := M.visible_seen
  have := M.exceptions_failed
  omega

theorem refined_unmarked_stops (ht : 3 ≤ (q.terminals J).card) :
    (∑ U ∈ M.owners, ((M.exceptional U).card:ℝ)) ≤
      2*(q.spare H J:ℝ) + 4*(((q.heavyClasses H J).card:ℝ)-1) + q.cycles J -
        (q.mainTerminals H T J).card + ((min (min (C.liveStrings H).card (q.largeStrings H J).card) (q.twoTerminals J \ q.marked J).card:ℕ):ℝ) ∧
    (M.visibleStops.card:ℝ) ≤ 2*(q.spare H J:ℝ) + 4*(((q.heavyClasses H J).card:ℝ)-1) -
      (q.mainTerminals H T J).card := by
  have h := q.classes_bound M.path.rel.1 M.path.base (q.relevant_two M.path.rel)
  have hk := q.classes_positive M.path.rel.2.1 H
  have exc := (Nat.cast_le (α:=ℝ)).mpr (M.refined_counts C ht).1
  have vis := (Nat.cast_le (α:=ℝ)).mpr (M.refined_counts C ht).2
  simp only [Nat.cast_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hk,
    Nat.cast_sub (by omega : 2*(q.heavyClasses H J).card ≤
      (q.terminals J).card-(q.isolates J).card),
    Nat.cast_sub (by omega : (q.isolates J).card ≤ (q.terminals J).card)] at exc vis
  unfold spare
  push_cast at exc vis ⊢
  constructor <;> linarith only [exc,vis]

theorem refined_stops (ht : 3 ≤ (q.terminals J).card) :
    (∑ U ∈ M.owners, ((M.exceptional U).card:ℝ)) ≤
      2*(q.spare H J:ℝ) + 4*(((q.heavyClasses H J).card:ℝ)-1) + q.cycles J -
        (q.mainTerminals H T J).card + ((min (C.liveStrings H).card (q.largeStrings H J).card:ℕ):ℝ) ∧
    (M.visibleStops.card:ℝ) ≤ 2*(q.spare H J:ℝ) + 4*(((q.heavyClasses H J).card:ℝ)-1) -
      (q.mainTerminals H T J).card := by
  have h := M.refined_unmarked_stops C ht
  exact ⟨h.1.trans (add_le_add le_rfl (Nat.cast_le.mpr (min_le_left _ _))),h.2⟩

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.refined_stops
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.refined_unmarked_stops
