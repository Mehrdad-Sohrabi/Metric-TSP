import Reservations.PathCarrierForest

/-!
# Claim (path:token), assembling unmarked edge sets of distinct blocks

A forest chosen in each block stays acyclic globally. Local original
labels can be combined into one labeling of the disjoint union,
preserving the physical multiset, including any repeated purchases.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search
set_option maxHeartbeats 3600000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children)

theorem glue_forest (T : Finset (Piece n) → Labels q.final.card)
    (hT : ∀ J ∈ q.blocks.blocks, Forest (T J) (q.blockEdges J)) :
    Forest (q.blocks.blocks.biUnion T) q.F := by
  let A := q.blocks.blocks.biUnion T
  have hd : (↑q.blocks.blocks : Set _).PairwiseDisjoint T :=
    fun _ hj _ hk hn => (q.disjoint_blocks hj hk hn).mono (hT _ hj).sub (hT _ hk).sub
  have hs : A ⊆ q.F := by
    intro e he
    obtain ⟨J,hj,h⟩ := mem_biUnion.mp he
    exact q.block_sub J ((hT _ hj).sub h)
  have hr : (edgeGraph A).Reachable = (edgeGraph q.F).Reachable := by
    funext i j
    apply propext
    refine ⟨fun h => h.mono (edgeGraph_mono hs),fun h => ?_⟩
    refine propagate_reachable h ((edgeGraph A).Reachable i) (.refl _) ?_
    intro a b ha he
    obtain ⟨he,hn⟩ := edgeGraph_adj.mp he
    rw [← q.block_partition] at he
    obtain ⟨J,hJ,he⟩ := mem_biUnion.mp he
    have h' : (edgeGraph (T J)).Reachable a b := by
      rw [(hT J hJ).reach]
      exact (edgeGraph_adj.mpr ⟨he,hn⟩).reachable
    exact ha.trans (h'.mono (edgeGraph_mono (fun _ he => mem_biUnion.mpr ⟨J,hJ,he⟩)))
  have hc : A.card + numComp q.F = q.final.card := by
    dsimp only [A]
    rw [card_biUnion hd,← q.pieces_card,pieces]
    refine Eq.trans ?_ q.blocks.rank
    congr 1
    refine sum_congr rfl fun J hJ => ?_
    have h := q.basis_card hJ (hT J hJ)
    omega
  obtain ⟨B,hB,_⟩ := extend (hs.trans q.F_sub) (empty_subset _)
    (by rw [edgeGraph_empty];exact isAcyclic_bot)
  have h := card_add_numComp_of_isAcyclic (hB.sub.trans (hs.trans q.F_sub)) hB.acyclic
  rw [numComp_eq_of_reachable_eq (hB.reach.trans hr)] at h
  have he : B = A := eq_of_subset_of_card_le hB.sub (Nat.add_right_cancel (hc.trans h.symm)).le
  have ha : (edgeGraph A).IsAcyclic := by rw [← he]; exact hB.acyclic
  exact ⟨hs,ha,hr⟩

theorem glue_acyclic (H : Finset (Piece n) → Labels q.final.card)
    (hs : ∀ J ∈ q.blocks.blocks, H J ⊆ q.blockEdges J)
    (ha : ∀ J ∈ q.blocks.blocks, (edgeGraph (H J)).IsAcyclic) :
    (edgeGraph (q.blocks.blocks.biUnion H)).IsAcyclic := by
  choose! T hT hsub using fun J hj => extend ((q.block_sub J).trans q.F_sub) (hs J hj) (ha J hj)
  exact isAcyclic_of_subset (biUnion_mono hsub) (q.glue_forest T hT).acyclic

theorem copies_as_sum {ι : Type*} (A : Finset ι) (l : ι → Label n) :
    copies A l = ∑ e ∈ A, ({l e} : Edges n) := by
  induction A using Finset.induction_on with
  | empty => simp [copies]
  | @insert a A ha ih =>
    rw [sum_insert ha,← ih]
    simp [copies,ha]

theorem label_union {ι : Type*} {m : ℕ} (Z : Finset ι) (H : ι → Labels m)
    (sep : (↑Z : Set _).PairwiseDisjoint H) (l : ι → Label m → Label n)
    [Nonempty (Label n)] :
    ∃ w : Label m → Label n, (∀ J ∈ Z, ∀ e ∈ H J, w e = l J e) ∧
      copies (Z.biUnion H) w = ∑ J ∈ Z, copies (H J) (l J) := by
  have h : ∀ e ∈ Z.biUnion H, ∃ b, ∀ J ∈ Z, e ∈ H J → b = l J e := by
    intro e he
    obtain ⟨J,hj,h⟩ := mem_biUnion.mp he
    refine ⟨l J e,fun K hk h' => ?_⟩
    have heq : J = K := by_contra fun ne => disjoint_left.mp (sep hj hk ne) h h'
    rw [heq]
  choose! w hw using h
  have hw' (J) (hj : J ∈ Z) (e) (he : e ∈ H J) : w e = l J e :=
    hw e (mem_biUnion.mpr ⟨J,hj,he⟩) J hj he
  refine ⟨w,hw',?_⟩
  rw [copies_as_sum,sum_biUnion sep]
  refine sum_congr rfl fun J hj => ?_
  rw [copies_as_sum]
  exact sum_congr rfl fun e he => by rw [hw' J hj e he]

end Reservations.Bands.Region.Schedule
