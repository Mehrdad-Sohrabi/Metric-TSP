import Reservations.PathAdvanceCutPrice
import Reservations.PathShoreBudget

/-!
# Deficits at lightly loaded terminals

Split off an arbitrary proper subset of vertices as singletons. Each
of them decreases the graphic rank by at least one and costs at most
its internal incident mass. This bound holds even at an articulation
with large mass in other blocks.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
open Paths.Search
set_option maxHeartbeats 3300000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J I : Finset (Piece n)}
  {U : Piece n}

def loadIn (J : Finset (Piece n)) (U : Piece n) :=
  ∑ V ∈ J, q.bond q.F U V

theorem loadIn_nn (hx : x ∈ subtourLP n) (J U) : 0 ≤ q.loadIn J U :=
  sum_nonneg fun _ _ => q.bond_nn hx ..

theorem mass_at_subset (hx : x ∈ subtourLP n) (hj : J ⊆ q.final) (hi : I ⊆ J)
    (hh : H ⊆ q.blockEdges J)
    (touch : ∀ U ∈ J \ I, ∀ V, (q.indexed H).Adj U V → V ∈ I) :
    (∑ e ∈ H, Incidence.mass x q.U e) ≤ ∑ U ∈ I, q.loadIn J U := by
  have hin : (∑ U ∈ I, q.reception H U) ≤ ∑ U ∈ I, q.loadIn J U := by
    refine sum_le_sum fun U _ => ?_
    rw [q.reception_local hj hh]
    refine sum_le_sum fun V _ => ?_
    by_cases h : (q.indexed H).Adj U V
    · rw [bond,ite_eq_left h,bond,ite_eq_left (q.indexed_mono (hh.trans (q.block_sub _)) h)]
    rw [bond,ite_eq_right h]
    exact q.bond_nn hx ..
  have hout : (∑ U ∈ J \ I, q.reception H U) ≤ ∑ U ∈ I, q.reception H U := by
    have h (U) (hu : U ∈ J \ I) : q.reception H U = ∑ V ∈ I, q.bond H V U := by
      simp_rw [q.bond_rev H _ U]
      symm
      refine sum_subset (hi.trans hj) fun V _ hv => ?_
      exact ite_eq_right (fun ha => hv (touch U hu V ha))
    rw [sum_congr rfl h,sum_comm]
    exact sum_le_sum fun V _ => sum_le_sum_of_subset_of_nonneg
      (sdiff_subset.trans hj) (fun _ _ _ => q.bond_nn hx ..)
  have ht := q.reception_block hj hh
  rw [← sum_sdiff hi] at ht
  linarith only [hin,hout,ht]

theorem cut_loading (hx : x ∈ subtourLP n) (hj : J ⊆ q.final) (hi : I ⊆ J)
    (hn : (J \ I).Nonempty) :
    (I.card:ℝ) - (∑ U ∈ I, q.loadIn J U) ≤ q.cutDeficit J := by
  have hj' : J \ I ⊆ q.final := sdiff_subset.trans hj
  obtain ⟨H,h,_⟩ := extend ((q.block_sub (J \ I)).trans q.F_sub) (empty_subset _)
    (by rw [edgeGraph_empty]; exact SimpleGraph.isAcyclic_bot)
  have hs : H ⊆ q.blockEdges J := by
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      obtain ⟨hf,hu,hv⟩ := q.block_mem.mp (h.sub he)
      exact q.block_mem.mpr ⟨hf,(mem_sdiff.mp hu).1,(mem_sdiff.mp hv).1⟩
  have hr : H.card + 1 + I.card ≤ J.card := by
    have size := card_add_numComp_of_isAcyclic (hs.trans ((q.block_sub J).trans q.F_sub)) h.acyclic
    have he : 0 < (clusters (q.indexed H) (J \ I)).card := card_pos.mpr (hn.image _)
    rw [q.local_numComp hj' h.sub] at size
    have h₁ := card_sdiff_add_card_eq_card hi
    have h₂ := card_sdiff_add_card_eq_card hj'
    omega
  have hcross : (∑ e ∈ q.blockEdges J \ induced (q.blockEdges J) H, Incidence.mass x q.U e) ≤
      ∑ U ∈ I, q.loadIn J U := by
    refine q.mass_at_subset hx hj hi sdiff_subset ?_
    rintro _ hu _ ⟨i,j,rfl,rfl,adj⟩
    obtain ⟨he,ne⟩ := edgeGraph_adj.mp adj
    obtain ⟨he,hno⟩ := mem_sdiff.mp he
    by_contra hn
    obtain ⟨hf,_,hv⟩ := q.block_mem.mp he
    apply hno
    refine mem_filter.mpr ⟨he,?_⟩
    change (edgeGraph H).Reachable i j
    rw [h.reach]
    exact (edgeGraph_adj.mpr ⟨q.block_mem.mpr ⟨hf,hu,mem_sdiff.mpr ⟨hv,hn⟩⟩,ne⟩).reachable
  have hr' : (H.card:ℝ) + 1 + I.card ≤ J.card := by exact_mod_cast hr
  refine le_trans ?_ (q.cutDeficit_ge hs)
  rw [cutGain]
  linarith only [hr',hcross]

theorem cut_at_child (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks) (hu : U ∈ J) :
    1 - q.loadIn J U ≤ q.cutDeficit J := by
  have hi := singleton_subset_iff.mpr hu
  have h := q.blocks.size_two hj
  have hc := card_sdiff_add_card_eq_card hi
  rw [card_singleton] at hc
  simpa using q.cut_loading hx (q.blocks.sub _ hj) hi (card_pos.mp (by omega))

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.cut_at_child
