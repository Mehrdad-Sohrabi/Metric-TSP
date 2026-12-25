import Reservations.PathContractedPools

/-!
# Section 6.4, one search bill that preserves the omitted premiums

We keep all unprescribed heavy-edge premiums intact for the grouped
charges. The bridge price uses the true deficient-bridge sum d_b.
Only the actual selected chords are charged their restoration price.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.BlockTrees
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing SimpleGraph
open Paths.Polygon.Problem Paths.Search
set_option maxHeartbeats 2500000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} (B : q.BlockTrees) (Q : Book q.F q.U)
  {stop : ℝ} (l : Label q.final.card → Label n)

theorem extra_bridges (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ e ∈ B.prescribed, Q.correction x e (l e)) ≤
      (∑ e ∈ B.fixed, Q.correction x e (l e)) + ρ*q.bridgeCredit := by
  have hs : B.fixed ⊆ B.prescribed := subset_union_left
  rw [← sum_sdiff hs,add_comm,bridgeCredit,mul_sum]
  refine add_le_add le_rfl ((sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (show B.prescribed \ B.fixed ⊆ q.largeBridges from ?_) ?_))
  · intro e he
    have hz := B.prescribed_supported (mem_sdiff.mp he).1
    have hh := (Q.average_range hx (q.prescribed_sub hz) (q.prescribed_bound hx hq _ hz)).2
    unfold Book.correction
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hh) (le_max_right _ _)
  · exact fun e he => (mem_union.mp (mem_sdiff.mp he).1).resolve_left (mem_sdiff.mp he).2
  exact fun _ _ _ => mul_nonneg rho_nn (le_max_right _ _)

def savings (g : Prices q.F (Q.rate B.prescribed stop) stop) :=
  ∑ e ∈ q.F \ q.prescribedPool, Incidence.mass x q.U e * Q.discount g e

def common (T : Labels q.final.card) (stop : ℝ) :=
  T.card + (∑ e ∈ q.F, Q.available x e) + (q.selectedChords Q B.prescribed T stop).card*(η*ρ) +
    stop*(2*q.steps.card + q.D/2 - q.bridgeCredit) + ρ*q.bridgeCredit

theorem search (hx : x ∈ subtourLP n) (hq : q.Full) (hs : ρ ≤ stop)
    (chords : Labels q.final.card) (t : Vec n) (ht : ∀ b, 0 ≤ t b) :
    let Q := q.quotations chords t ht
    ∃ g : Prices q.F (Q.rate B.prescribed stop) stop, ∃ T l,
      SearchTree q.F (Q.rate B.prescribed stop) T ∧ B.prescribed ⊆ T ∧
      q.Purchases Q B.prescribed T stop l t ∧
      (∑ e ∈ T, q.trackedCost c t R.price Q B.prescribed stop e (l e)) +
      R.price*(stop*q.attachmentCount + B.savings Q g + ∑ e ∈ q.heavyEdges \ B.fixed,
        Q.available x e) ≤
        R.price*(B.common Q T stop + ∑ e ∈ B.fixed, Q.correction x e (l e)) := by
  let Q := q.quotations chords t ht
  have hs' := rho_nn.trans hs
  have hb : q.deficient ⊆ B.prescribed := (filter_subset _ _).trans subset_union_right
  have hh := B.prescribed_supported.trans q.prescribed_sub
  obtain ⟨g,T,hT,hsub,hcost⟩ := q.price_search hx hs'
    (fun e he => Q.rate_range B.prescribed stop hs' he) hb
    (fun _ he => (mem_filter.mp (mem_filter.mp he).1).2.1) hh
    (fun _ he => ite_eq_left he) B.prescribed_acyclic
  obtain ⟨l,hl⟩ := q.purchase chords t ht hx hsub hT.sub
    (fun _ he => q.prescribed_bound hx hq _ (B.prescribed_supported he)) hs
  refine ⟨g,T,l,hT,hsub,hl,?_⟩
  apply (add_le_add (q.purchase_cost hsub hl) le_rfl).trans
  rw [← mul_add,common,savings,attachmentCount]
  apply mul_le_mul_of_nonneg_left _ (d.positive R.level).le
  rw [q.credit_eq] at hcost
  have hsum := B.search_refund Q g hx
  have hbr := B.extra_bridges Q l hx hq
  dsimp only [Q] at hsum hcost hbr
  linarith only [hsum,hcost,hbr]

end Reservations.Bands.Region.Schedule.BlockTrees
