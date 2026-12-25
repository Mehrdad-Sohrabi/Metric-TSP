import Reservations.CloudDensityPeak

/-! # Paying simultaneous subpool choices

The rank calculation of PathSelectedCuts is applied to the best local
subpools. Their supports are contained in the original circuit support,
so the root correction is still incurred just once. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
open Paths.Search
set_option maxHeartbeats 2500000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) (D : Finset (Finset (Piece n))) {J : Finset (Piece n)}

def selectedPool := D.biUnion fun J => (q.bestCut J).pool
def selectedForest := D.biUnion fun J => (q.bestCut J).tree
def selectedSpan := induced q.F (q.selectedPool D)
theorem selected_region : q.selectedPool D ⊆ q.F := by
  intro e he
  obtain ⟨J,_,h⟩ := mem_biUnion.mp he
  exact (q.bestCut J).in_region h

theorem selected_rank :
    (q.final.card : ℝ) - numComp (q.selectedSpan D) ≤
      ∑ J ∈ D, ((q.bestCut J).tree.card:ℝ) := by
  have hb : q.selectedForest D ⊆ q.selectedPool D := by
    intro e he
    obtain ⟨J,hj,h⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨_,hj,(q.bestCut J).basis.sub h⟩
  have hcomp : numComp (q.selectedSpan D) = numComp (q.selectedForest D) := by
    rw [selectedSpan,rank_induced q.F_sub (q.selected_region D)]
    apply numComp_eq_of_reachable_eq
    funext i j
    apply propext
    refine ⟨fun h => ?_,fun h => h.mono (edgeGraph_mono hb)⟩
    refine propagate_reachable h ((edgeGraph (q.selectedForest D)).Reachable i) (.refl _) ?_
    intro u v hu he
    obtain ⟨J,hj,h⟩ := mem_biUnion.mp (edgeGraph_adj.mp he).1
    have hs : (q.bestCut J).tree ⊆ q.selectedForest D :=
      fun _ ht => mem_biUnion.mpr ⟨J,hj,ht⟩
    apply hu.trans
    refine Reachable.mono (edgeGraph_mono hs) ?_
    rw [(q.bestCut J).basis.reach]
    exact (edgeGraph_adj.mpr ⟨h,he.ne⟩).reachable
  have hf := hb.trans ((q.selected_region D).trans q.F_sub)
  obtain ⟨E,h,_⟩ := extend hf (empty_subset _) (by rw [edgeGraph_empty]; exact isAcyclic_bot)
  have hc := card_add_numComp_of_isAcyclic (h.sub.trans hf) h.acyclic
  rw [numComp_eq_of_reachable_eq h.reach,← hcomp] at hc
  have hs : (q.selectedForest D).card ≤ ∑ J ∈ D, (q.bestCut J).tree.card := card_biUnion_le
  have he := (card_le_card h.sub).trans hs
  rw [sub_le_iff_le_add,← Nat.cast_sum]
  exact_mod_cast (by omega : q.final.card ≤
    (∑ J ∈ D, (q.bestCut J).tree.card) + numComp (q.selectedSpan D))


theorem selected_support (hD : D ⊆ q.cyclic) :
    q.Supported (q.selectedSpan D) (q.patchSupport q.cyclic) := by
  refine Supported.induced ?_
  intro e he i hi
  obtain ⟨J,hj,h⟩ := mem_biUnion.mp he
  have mem : e ∈ q.patchPool q.cyclic :=
    mem_biUnion.mpr ⟨J,hD hj,(q.bestCut J).sub_circuit h⟩
  exact q.patch_support _ e (subset_induced q.F_sub (q.patch_region _) mem) i hi

theorem selected_capture (hx : x ∈ subtourLP n) (h : J ∈ D) :
    q.peakCut J + 2*((q.bestCut J).tree.card:ℝ) ≤
      2*∑ e ∈ q.portion (q.selectedSpan D) J, Incidence.mass x q.U e :=
  (q.bestCut J).capacity_mono hx (fun _ he => mem_biUnion.mpr ⟨_,h,he⟩)

theorem selected_bound (hx : x ∈ subtourLP n) (hD : D ⊆ q.cyclic) :
    (∑ J ∈ D, q.peakCut J) ≤
      (∑ U ∈ q.patchSupport q.cyclic, (cutSum x U - 2)) + topExtra R := by
  have hh := sum_le_sum (s := D) fun J hj => q.selected_capture D hx hj
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hh
  have hr : q.selectedSpan D ⊆ q.F := filter_subset _ _
  have he : (∑ J ∈ D, ∑ e ∈ q.portion (q.selectedSpan D) J, Incidence.mass x q.U e) ≤
      ∑ e ∈ q.selectedSpan D, Incidence.mass x q.U e := by
    rw [← q.portion_sum hr]
    refine sum_le_sum_of_subset_of_nonneg (hD.trans (filter_subset _ _)) fun J _ _ => ?_
    refine sum_nonneg fun e _ => ?_
    induction e using Sym2.ind
    exact pairSum_nonneg hx.1 _ _

  have hq' := q.supported_rank hx hr (q.selected_support D hD) (q.patch_vertices _ Subset.rfl)
  linarith only [hh,he,hq',q.selected_rank D]

theorem positive_selected (hx : x ∈ subtourLP n) :
    (∑ J ∈ q.cyclic, max (q.peakCut J) 0) ≤
      (∑ U ∈ q.patchSupport q.cyclic, (cutSum x U - 2)) + topExtra R := by
  have h := q.selected_bound _ hx (filter_subset (fun J => 0 ≤ q.peakCut J) q.cyclic)
  rw [sum_filter] at h
  refine le_trans (le_of_eq (sum_congr rfl fun J _ => ?_)) h
  split
  next he => exact max_eq_left he
  next he => exact max_eq_right (le_of_not_ge he)

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.positive_selected
