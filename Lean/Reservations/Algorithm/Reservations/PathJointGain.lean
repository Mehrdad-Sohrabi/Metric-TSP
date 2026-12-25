import Reservations.PathGain

/-!
# The recovered path credit together with the enhanced pair rebates
A single line, or several disjoint position ranges, can use the same
join as the pair removals. The unblocked condition includes the actual
kept member of each pair.
-/
noncomputable section
namespace Reservations.Paths
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 1500000

variable {n m : ℕ} {c x : Vec n} {ι : Type} {F : Edges n}

theorem crossings_sum (A : Piece n) (G H : Edges n) :
    crossings A (G+H) = crossings A G + crossings A H := by
  simp only [crossings,Multiset.filter_add,Multiset.card_add]

theorem crossings_none {A : Piece n} {G : Edges n} (h : Closed A G) :
    crossings A G = 0 := by
  have he : G.filter (fun e => e ∈ cutEdges A) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro e he
    exact h e (Multiset.mem_filter.mp he).1 (Multiset.mem_filter.mp he).2
  rw [crossings,he,Multiset.card_zero]

namespace Strings

def augment (S : Strings ι F) (G : Edges n) : Strings ι (F+G) where
  chosen := S.chosen
  cell := S.cell
  pos := S.pos
  next := S.next
  targets := S.targets
  reserved := S.reserved
  allowed := S.allowed
  pieces := by
    intro p u hu v hv
    refine (S.pieces p u hu v hv).mono ?_
    intro a b h
    exact ⟨Multiset.mem_add.mpr (.inl h.1),h.ne⟩
  disjoint := S.disjoint
  successor := S.successor
  available := S.available
  positions := S.positions
  oriented := S.oriented
  chain_edges := by
    intro i hi b hb p h₁ h₂
    rcases S.chain_edges i hi b hb p h₁ h₂ with ⟨e,he,hl⟩|h
    · exact .inl ⟨e,Multiset.mem_add.mpr (.inl he),hl⟩
    · exact .inr h
  confined := S.confined
  designated := S.designated

theorem same_saving (S : Strings ι F) (G : Edges n) (c x : Vec n) :
    (∑ i ∈ (S.augment G).chosen, (S.augment G).saving c x i) =
      ∑ i ∈ S.chosen, S.saving c x i := by
  refine sum_congr rfl fun i hi => ?_
  have he : c ((S.augment G).repair c i) = c (S.repair c i) :=
    le_antisymm ((S.augment G).repair_min c hi (S.repair_mem c hi))
      (S.repair_min c hi ((S.augment G).repair_mem c hi))
  rw [saving,he]
  rfl

end Strings

namespace Polygon.Problem
variable {P : Problem} {L : Layout P} {B : Line L n} {g : Geometry P} {s : ℝ} {A : Finset ℕ}

def Line.with_attachments (B : Line L n) (h : P.stable A) (G : Edges n)
    (he : ∀ i ∈ A, Even (crossings (B.cell i) (B.fixed+G))) :
    ((B.strings h).augment G).Unblocked where
  base := B.fixed + G + copies (B.outside A) B.label
  pred := B.predecessor
  back := L.back
  retained := by
    change B.kept A + G = B.fixed + G + copies (B.outside A) B.label + copies A B.predecessor
    rw [B.predecessor_split h]; ac_rfl
  even := by
    intro i hi
    change Even (crossings (B.cell i) (B.fixed + G + copies (B.outside A) B.label))
    rw [crossings_sum,crossings_none (B.no_cross h hi),add_zero]
    exact he i hi
  adjacent := by
    intro i hi
    have hs := L.pred_step (h.1 hi) (B.interior i (h.1 hi)).1
    change length i (L.back i) = 1
    unfold length
    omega
  predecessor := fun _ hi => B.previous (h.1 hi)
  independent := fun _ hi _ hj hn => L.separated h hi hj hn

theorem Prices.joint (H : Prices B g s c x)
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (Q : Incidence.Plan n m) (hbase : Q.G = B.whole)
    (K R : Fin m → Label n) (hs : Q.swapped K R)
    (ho : ∀ i, Odd (crossings (Q.U i) (Q.G + copies univ K)))
    (away : ∀ i ∈ P.vertices, ∀ j, B.reserve i ∉ cutEdges (Q.U j))
    (he : ∀ i ∈ P.vertices, Even (crossings (B.cell i) (B.fixed+copies univ K))) :
    ∃ A, P.stable A ∧ (∀ A', P.stable A' → P.score A' ≤ P.score A) ∧
      TourAt c (cost c Q.full + lpCost c x/2 + H.spent A +
        s*((∑ i, g.reserve i)+(∑ e, g.covered e) - ζ*(∑ i, g.w i)) -
        ∑ j, Pair.credit Q R c x j) := by
  obtain ⟨A,h,hmax,ht⟩ := g.selection
  let G := copies univ K
  have hsplit := hbase.trans (B.reserve_split h)
  have hp (j) : Odd (crossings (Q.U j) (B.kept A + G)) := by
    have hclosed : Closed (Q.U j) (copies A B.reserve) :=
      closed_copies.mpr fun i hi => away _ (h.1 hi) j
    have hh := ho j
    rw [hsplit,add_right_comm,crossings_sum,crossings_none hclosed,add_zero] at hh
    exact hh
  let S := (B.strings h).augment G
  have u := B.with_attachments h G (fun i hi => he _ (h.1 hi))
  have hh := joint_tour hn hc hx Q K R hs S u hsplit hp
  unfold S at hh
  rw [Strings.same_saving] at hh
  obtain ⟨v,w,hw,hprice⟩ := hh
  have chosen : (B.strings h).chosen = A := rfl
  rw [chosen] at hprice
  refine ⟨A,h,hmax,v,w,hw,?_⟩
  linarith only [hprice,H.score_covered hc hx h,mul_le_mul_of_nonneg_left ht H.positive.le]

end Polygon.Problem
end Reservations.Paths
