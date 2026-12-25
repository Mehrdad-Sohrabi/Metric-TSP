import CloudJointMateWindow
import Reservations.SiteTodayKept

/-! The simultaneous clipped cost bound holds for the specific
predecessor-connectivity rule, including cost ties. -/
noncomputable section
namespace Reservations.Paper.Cable.Mate
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes
set_option maxHeartbeats 1800000
set_option maxRecDepth 10500

open scoped Classical
open Windows Bands ContactFamily
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} (F : ContactFamily L T)

def trees (j : ℤ) (K : Piece n) :=
  plant T c (d.s j) (ceiling d j (F.h j)) (F.rest j K)

theorem tree_price (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (j : ℤ) (hj : j ∈ F.levels) (K : Piece n) (hk : K ∈ F.pieces j) :
    F.validTree j K (trees F j K) ∧ F.change j K (trees F j K) ≤
      (∑ e ∈ F.old j K, widthLeft d j (F.h j) e) -
        ∑ e ∈ insideEdges K, widthLeft d j (F.h j) e * x e := by
  obtain ⟨cell,sub,ne,join⟩ := F.valid j hj K hk
  have proper : F.rest j K ≠ univ := by
    obtain ⟨a,ha⟩ := cell.nonempty
    intro he
    have hm : a ∈ F.rest j K := by rw [he]; exact mem_univ _
    exact (mem_sdiff.mp hm).2 ha
  have bot := (floor_ge d j).trans (floor_ceiling d j (F.widths j hj).1.le)
  obtain ⟨early,low,ac,reach,hcard,span⟩ := plant_spec hx hc ne proper bot
    (isAcyclic_edgeGraph_of_isSpanningTree hT.tree) join
  have subO : F.old j K ⊆ T := inter_subset_left.trans inter_subset_left
  have kept : ∀ e ∈ F.old j K, c e < d.s j → e ∈ F.childTree j K ∪ trees F j K := by
    intro e he hl
    exact mem_union.mpr ((below_cell cell (subO he) (mem_inter.mp he).2 hl).imp_right
      (fun hi => early (mem_inter.mpr ⟨subO he,mem_filter.mpr ⟨hi,hl⟩⟩)))
  have card : (F.childTree j K).card + 1 + (F.rest j K).card = K.card := by
    rw [childTree,L.cellTree_card hT cell,add_comm]
    exact card_sdiff_add_card_eq_card sub
  have paid := replacement_cost L hc (F.widths j hj) (sdiff_subset (s:=K)) low span
    (cellTree_low T j _) kept (reached_card hT hk) hcard card
  refine ⟨⟨low,ac,reach,kept⟩,?_⟩
  rw [change]
  change _ + _ ≤ _ + _ + _ at paid
  exact sub_le_iff_le_add.mpr (sub_le_iff_le_add'.mpr (by
    rw [←add_assoc]
    exact paid))

theorem trees_spec (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) :
    Assembly.Discount.Cutoff.Valid F (trees F) ∧
    cost (clipped d) (F.edited (trees F)) - F.correction ≤
      cost (clipped d) W.plan.full + (F.windows hT).earned := by
  have valid : Assembly.Discount.Cutoff.Valid F (trees F) :=
    fun j hj K hk => (tree_price F hc hT j hj K hk).1
  have le : (∑ j ∈ F.levels, ∑ K ∈ F.pieces j, F.change j K (trees F j K)) ≤
      (F.windows hT).earned :=
    sum_le_sum fun j hj => sum_le_sum fun K hk => (tree_price F hc hT j hj K hk).2
  refine ⟨valid,?_⟩
  rw [F.edited_cost (trees F) hT valid,W.full,correction]
  change _ ≤ (∑ e ∈ T, clipped d e) + _
  simp only [change,sum_sub_distrib,sum_add_distrib] at le ⊢
  linarith only [le]

end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.trees_spec
