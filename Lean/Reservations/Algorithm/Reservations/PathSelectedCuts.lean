import Reservations.PathSupportedRank
import Reservations.PathLocalPressure

/-!
# Sections 6.7–6.8, the simultaneous cut for any subfamily of blocks
The span is formed after taking the union. The correction for the whole
vertex set is therefore paid only once for each given selection.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
open Paths.Search
set_option maxHeartbeats 2500000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) (D : Finset (Finset (Piece n))) {J : Finset (Piece n)}

def patchPool := D.biUnion fun J => (q.circuit J).pool
def patchForest := D.biUnion fun J => (q.circuit J).tree
def patchSpan := induced q.F (q.patchPool D)
def patchSupport := D.biUnion fun J => q.vertices (q.circuit J).pool J

theorem patch_region : q.patchPool D ⊆ q.F := by
  intro e he
  obtain ⟨J,_,h⟩ := mem_biUnion.mp he
  exact (q.circuit J).in_region h

theorem patch_support : q.Supported (q.patchSpan D) (q.patchSupport D) := by
  refine Supported.induced ?_
  intro e he i hi
  obtain ⟨J,hj,h⟩ := mem_biUnion.mp he
  refine mem_biUnion.mpr ⟨J,hj,?_⟩
  have hu := q.self_support (q.circuit J).in_block h
  induction e using Sym2.ind with
  | _ u v =>
    rcases Sym2.mem_iff.mp hi with rfl|rfl
    · exact (q.block_mem.mp hu).2.1
    exact (q.block_mem.mp hu).2.2

theorem patch_vertices (hD : D ⊆ q.cyclic) : q.patchSupport D ⊆ q.final := by
  intro U hu
  obtain ⟨J,hj,h⟩ := mem_biUnion.mp hu
  exact q.blocks.sub J (mem_filter.mp (hD hj)).1 (mem_filter.mp h).1

theorem patch_rank :
    (q.final.card : ℝ) - numComp (q.patchSpan D) ≤
      ∑ J ∈ D, ((q.circuit J).tree.card:ℝ) := by
  have hb : q.patchForest D ⊆ q.patchPool D := by
    intro e he
    obtain ⟨J,hj,h⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨_,hj,(q.circuit J).basis.sub h⟩
  have hcomp : numComp (q.patchSpan D) = numComp (q.patchForest D) := by
    rw [patchSpan,rank_induced q.F_sub (q.patch_region D)]
    apply numComp_eq_of_reachable_eq
    funext i j
    apply propext
    refine ⟨fun h => ?_,fun h => h.mono (edgeGraph_mono hb)⟩
    refine propagate_reachable h ((edgeGraph (q.patchForest D)).Reachable i) (.refl _) ?_
    intro u v hu he
    obtain ⟨J,hj,h⟩ := mem_biUnion.mp (edgeGraph_adj.mp he).1
    have hs : (q.circuit J).tree ⊆ q.patchForest D :=
      fun _ ht => mem_biUnion.mpr ⟨J,hj,ht⟩
    apply hu.trans
    refine Reachable.mono (edgeGraph_mono hs) ?_
    rw [(q.circuit J).basis.reach]
    exact (edgeGraph_adj.mpr ⟨h,he.ne⟩).reachable
  have hf := hb.trans ((q.patch_region D).trans q.F_sub)
  obtain ⟨E,h,_⟩ := extend hf (empty_subset _) (by rw [edgeGraph_empty]; exact isAcyclic_bot)
  have hc := card_add_numComp_of_isAcyclic (h.sub.trans hf) h.acyclic
  rw [numComp_eq_of_reachable_eq h.reach,← hcomp] at hc
  have hs : (q.patchForest D).card ≤ ∑ J ∈ D, (q.circuit J).tree.card := card_biUnion_le
  have he := (card_le_card h.sub).trans hs
  rw [sub_le_iff_le_add,← Nat.cast_sum]
  exact_mod_cast (by omega : q.final.card ≤
    (∑ J ∈ D, (q.circuit J).tree.card) + numComp (q.patchSpan D))

def netPressure (J : Finset (Piece n)) := q.exposedPressure J - q.overcharge J

theorem patch_capture (hx : x ∈ subtourLP n) (h : J ∈ D) :
    q.netPressure J + 2*((q.circuit J).tree.card:ℝ) + (q.circuit J).surplus ≤
      2*∑ e ∈ q.portion (q.patchSpan D) J, Incidence.mass x q.U e := by
  have hs : (q.circuit J).pool ⊆ q.patchPool D := fun _ he => mem_biUnion.mpr ⟨_,h,he⟩
  rw [netPressure,exposedPressure,patchSpan]
  linarith only [q.exposed_le hx hs]

theorem patch_bound (hx : x ∈ subtourLP n) (hD : D ⊆ q.cyclic) :
    (∑ J ∈ D, q.netPressure J) + (∑ J ∈ D, (q.circuit J).surplus) ≤
      (∑ U ∈ q.patchSupport D, (cutSum x U - 2)) + topExtra R := by
  have hh := sum_le_sum (s := D) fun J hj => q.patch_capture D hx hj
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at hh
  have hr : q.patchSpan D ⊆ q.F := filter_subset _ _
  have he : (∑ J ∈ D, ∑ e ∈ q.portion (q.patchSpan D) J, Incidence.mass x q.U e) ≤
      ∑ e ∈ q.patchSpan D, Incidence.mass x q.U e := by
    rw [← q.portion_sum hr]
    refine sum_le_sum_of_subset_of_nonneg (hD.trans (filter_subset _ _)) fun J _ _ => ?_
    refine sum_nonneg fun e _ => ?_
    induction e using Sym2.ind
    exact pairSum_nonneg hx.1 _ _
  have hq' := q.supported_rank hx hr (q.patch_support D) (q.patch_vertices D hD)
  linarith only [hh,he,hq',q.patch_rank D]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.patch_bound
