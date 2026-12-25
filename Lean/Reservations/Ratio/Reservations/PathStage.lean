import Reservations.PathPrescribedForest

/-!
# Two stages of the path search
Both forests, all individual label purchases and all scores are
constructed. The comparison applies to every valid unblocked path
embedding in the resulting forest, with its exterior graph.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Search Paths.Polygon Paths.Polygon.Problem Residual
set_option maxHeartbeats 2600000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {stop : ℝ}

def deficient := q.largeBridges.filter fun e => Incidence.mass x q.U e < 1

def bridgeCredit := ∑ e ∈ q.largeBridges, max (1-Incidence.mass x q.U e) 0

theorem credit_eq : q.prescribedDeficit q.deficient = q.bridgeCredit := by
  rw [prescribedDeficit,deficient,sum_filter,bridgeCredit]
  refine sum_congr rfl fun e he => ?_
  split
  · rename_i h
    exact (max_eq_left (sub_nonneg.mpr h.le)).symm
  rename_i h
  exact (max_eq_right (sub_nonpos.mpr (le_of_not_gt h))).symm

theorem bridgeCredit_bound (hx : x ∈ subtourLP n) :
    q.bridgeCredit + (∑ s ∈ q.steps, (s.increase R:ℝ)) ≤ q.D / 2 := by
  rw [add_comm]
  apply le_trans _ (q.bridge_deficit hx)
  apply add_le_add le_rfl
  rw [bridgeCredit,largeBridges,sum_filter,bridge]
  refine sum_le_sum fun e he => ?_
  split
  · rename_i h
    rw [ite_eq_left h.1,max_comm]
  split
  · exact le_max_left _ _
  exact le_rfl

theorem stages (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) (hq : q.Full)
    (hs : ρ ≤ stop) (chords : Labels q.final.card) (t : Vec n) (ht : ∀ b, 0 ≤ t b)
    (p : Vec q.final.card) :
    let Q := q.quotations chords t ht
    ∃ H, SearchTree q.prescribedPool p H ∧ q.largeBridges ⊆ H ∧
    ∃ g : Paths.Search.Prices q.F (Q.rate H stop) stop, ∃ T l,
      SearchTree q.F (Q.rate H stop) T ∧ ∃ hsub : H ⊆ T, ∃ hl : q.Purchases Q H T stop l t,
      ∀ (D : Diagram) (E : q.Embedding D H) (a : E.Tests T chords)
        (G : Edges n) (hG : ∀ i, Joined G (q.U i)),
        (∀ i ∈ D.vertices, Even (crossings (E.cell i) G)) →
        (∀ e ∈ G, ¬ e.IsDiag) → (q.scaffold G).Connected →
        let z := a.position hsub hl.label hG
        let geom := (z.data t ht hx hq g).tags.geometry
        TourAt c (cost c G + lpCost c x/2 + R.price*((R.children.card:ℝ)-1 +
          (∑ e ∈ q.F, Q.available x e) + (∑ e ∈ H, Q.correction x e (l e)) +
          (q.selectedChords Q H T stop).card*(η*ρ) +
          stop*(2*q.steps.card + q.D/2 - q.bridgeCredit) +
          (∑ i, geom.reserve i) - ζ*(∑ i : D.skeleton.Vertex, q.netWeight (E.line hsub hl.label hG) i.val) - (1+stop)*q.attachmentCount)) := by
  obtain ⟨H,hH,hb,hh,hz⟩ := q.prescribed_forest hx hq p
  refine ⟨H,hH,hb,?_⟩
  rw [← q.credit_eq]
  exact q.unblocked hn hc hx hq hs chords t ht ((filter_subset _ _).trans hb)
    (fun e he => (mem_filter.mp (mem_filter.mp he).1).2.1) hh hz hH.forest

end Reservations.Bands.Region.Schedule
