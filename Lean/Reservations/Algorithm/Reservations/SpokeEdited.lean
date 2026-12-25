import Reservations.SpokeAllLevels

/-!
# Actual multiset of edited internal trees across several levels

The contact subtrees and the retained cheap labels can occur in the
price comparison at multiple levels. The *removed* labels are disjoint.
Consequently the sum of the changes is exactly the price difference of
the edited multiset, even for nested reached pieces.
-/

noncomputable section
namespace Reservations.Bands.Schedules.ContactFamily
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Spokes.Windows
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {K₀ T : Labels n} (F : ContactFamily P T)
    (Z : ℤ → Piece n → Labels n)

def newLabels (j : ℤ) (K : Piece n) := F.childTree j K ∪ Z j K
def deleted (j : ℤ) (K : Piece n) := F.old j K \ F.newLabels Z j K
def added (j : ℤ) (K : Piece n) := F.newLabels Z j K \ F.old j K
def deletedAt (j : ℤ) := (F.pieces j).biUnion (F.deleted Z j)
def deletedAll := F.levels.biUnion (F.deletedAt Z)
def edited : Edges n := (T \ F.deletedAll Z).val +
  ∑ j ∈ F.levels, ∑ K ∈ F.pieces j, (F.added Z j K).val

theorem deleted_sub : F.deletedAll Z ⊆ T := by
  intro e he
  obtain ⟨j,-,h⟩ := mem_biUnion.mp he
  obtain ⟨K,-,h'⟩ := mem_biUnion.mp h
  exact (mem_inter.mp (mem_inter.mp (mem_sdiff.mp h').1).1).1

theorem disjoint_pieces (hT : Greedy P.priorityKey T) {j : ℤ} (hj : j ∈ F.levels) :
    (F.pieces j : Set (Piece n)).PairwiseDisjoint (F.deleted Z j) := by
  have pref := reached_prefix hT ((floor_pos d j).trans_le (floor_ceiling d j (F.widths j hj).1.le))
    (F.contacts j) (F.free j hj)
  intro K hk J hj' ne
  refine disjoint_left.mpr fun e he hf => ?_
  obtain ⟨a,ha⟩ : ∃ a, a ∈ e := by
    induction e using Sym2.ind with
    | h a b => exact ⟨a,Sym2.mem_mk_left a b⟩
  exact disjoint_left.mp (pref.disj K hk J hj' ne)
    ((mem_insideEdges.mp (mem_inter.mp (mem_sdiff.mp he).1).2).2 a ha)
    ((mem_insideEdges.mp (mem_inter.mp (mem_sdiff.mp hf).1).2).2 a ha)

theorem disjoint_levels
    (valid : ∀ j ∈ F.levels, ∀ K ∈ F.pieces j, F.validTree j K (Z j K)) :
    (F.levels : Set ℤ).PairwiseDisjoint (F.deletedAt Z) := by
  have sep (j k : ℤ) (hj : j ∈ F.levels) (hk : k ∈ F.levels) (lt : j < k) :
      Disjoint (F.deletedAt Z j) (F.deletedAt Z k) := by
    refine disjoint_left.mpr fun e he hf => ?_
    obtain ⟨K,-,h₁⟩ := mem_biUnion.mp he
    obtain ⟨J,hJ,h₂⟩ := mem_biUnion.mp hf
    have hu : c e < ceiling d j (F.h j) :=
      (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_inter.mp (mem_sdiff.mp h₁).1).1).2).1).2
    have hl : c e < d.s k := hu.trans
      ((inside_band d j (F.widths j hj).2).trans_le (d.monotone (by omega)))
    exact (mem_sdiff.mp h₂).2 ((valid k hk J hJ).2.2.2 e (mem_sdiff.mp h₂).1 hl)
  intro j hj k hk ne
  exact (lt_or_gt_of_ne ne).elim (sep j k hj hk) fun lt => (sep k j hk hj lt).symm

theorem single_cost {j : ℤ} {K : Piece n} (h : F.validTree j K (Z j K)) :
    (∑ e ∈ F.added Z j K, clipped d e) - (∑ e ∈ F.deleted Z j K, clipped d e) =
      (∑ e ∈ F.childTree j K, clipped d e) + (∑ e ∈ Z j K, clipped d e) -
      (∑ e ∈ F.old j K, clipped d e) := by
  have disj : Disjoint (F.childTree j K) (Z j K) := by
    refine disjoint_left.mpr fun e he hf => ?_
    obtain ⟨a,ha⟩ : ∃ a, a ∈ e := by
      induction e using Sym2.ind with
      | h a b => exact ⟨a,Sym2.mem_mk_left a b⟩
    exact (mem_sdiff.mp ((mem_insideEdges.mp (mem_filter.mp (h.1 hf)).1).2 a ha)).2
      ((mem_insideEdges.mp (cellTree_inside _ _ _ he)).2 a ha)
  have a : F.added Z j K = F.newLabels Z j K \ (F.newLabels Z j K ∩ F.old j K) := by
    ext e
    simp only [added,mem_sdiff,mem_inter]
    tauto
  have b : F.deleted Z j K = F.old j K \ (F.newLabels Z j K ∩ F.old j K) := by
    ext e
    simp only [deleted,mem_sdiff,mem_inter]
    tauto
  rw [a,b,sum_sdiff_eq_sub inter_subset_left, sum_sdiff_eq_sub inter_subset_right,
    sub_sub_sub_cancel_right, newLabels, sum_union disj]

def edgePrice (p : Vec n) : Edges n →+ ℝ where
  toFun := cost p
  map_zero' := rfl
  map_add' := cost_add p

theorem edited_cost (hT : Greedy P.priorityKey T)
    (valid : ∀ j ∈ F.levels, ∀ K ∈ F.pieces j, F.validTree j K (Z j K)) :
    cost (clipped d) (F.edited Z) =
      (∑ e ∈ T, clipped d e) +
      ∑ j ∈ F.levels, ∑ K ∈ F.pieces j, ((∑ e ∈ F.childTree j K, clipped d e) +
        (∑ e ∈ Z j K, clipped d e) - (∑ e ∈ F.old j K, clipped d e)) := by
  have plus : cost (clipped d) (∑ j ∈ F.levels, ∑ K ∈ F.pieces j, (F.added Z j K).val) =
      ∑ j ∈ F.levels, ∑ K ∈ F.pieces j, ∑ e ∈ F.added Z j K, clipped d e := by
    change edgePrice (clipped d) _ = _
    simp only [map_sum]
    rfl
  have minus : (∑ e ∈ F.deletedAll Z, clipped d e) =
      ∑ j ∈ F.levels, ∑ K ∈ F.pieces j, ∑ e ∈ F.deleted Z j K, clipped d e := by
    rw [deletedAll,sum_biUnion (F.disjoint_levels Z valid)]
    exact sum_congr rfl fun j hj => sum_biUnion (F.disjoint_pieces Z hT hj)
  rw [edited,cost_add,plus]
  change (∑ e ∈ T \ F.deletedAll Z, clipped d e) + _ = _
  rw [sum_sdiff_eq_sub (F.deleted_sub Z),minus,sub_add_eq_add_sub,add_sub_assoc,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun K hK => F.single_cost Z (valid j hj K hK)


/-- The simultaneous tree-change inequality in the edited multiset.
The ordinary site savings on the left are the pre-completion benchmark. -/
theorem edited_budget (Q : Realized P T)
    (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K₀) (hT : Greedy P.priorityKey T) :
    ∃ Y : ℤ → Piece n → Labels n,
      (∀ j ∈ F.levels, ∀ K ∈ F.pieces j, F.validTree j K (Y j K)) ∧
      cost (clipped d) (F.edited Y) -
        (∑ i, Incidence.both (Q.plan.rate x i) (clipped d (Q.plan.alt i))
          (clipped d (Q.plan.a i)) (clipped d (Q.plan.b i))) -
        (∑ j ∈ F.levels, ∑ K ∈ F.pieces j,
          floorPrice d j * (F.h j/2 * (cutSum x (F.rest j K) - cutSum x K) - 1)) ≤
        1 + (Grid.metricData hn hc hx unit hK).D d.u -
        (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u -
        (∑ i, Q.gain i) - Q.bonus := by
  obtain ⟨Y,valid,bound⟩ := F.all_replacements Q hn hc unit hK hT
  refine ⟨Y,valid,?_⟩
  rw [F.edited_cost Y hT valid]
  rw [ordinary,Q.full] at bound
  have h₁ : cost (clipped d) T.val = ∑ e ∈ T, clipped d e := rfl
  rw [h₁] at bound
  simp only [change,sum_sub_distrib,sum_add_distrib] at bound ⊢
  linarith only [bound]

end Reservations.Bands.Schedules.ContactFamily
