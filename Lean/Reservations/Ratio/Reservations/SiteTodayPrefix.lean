import Reservations.SiteTodayPhysical
/-!
# Local-to-global connectivity across every band (§11)

Use a least failed original tree edge, ranked by the real lower
endpoint of its band. All lower labels are already joined in the
target graph. No bound on the number or the range of price levels
is required. Zero-cost labels are treated separately.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {j : ℤ} {V : Piece n} {G N : Edges n}

def Through (d : Bands c x) (j : ℤ) (N : Edges n) : Prop :=
  ∀ a b, c s(a,b) < d.s j → (support N).Reachable a b

theorem Through.joined (H : Through d j N) (cell : d.Cell j V) : Joined N V := by
  intro a ha b hb
  exact transport (cell.reach ha hb) (fun u v he => H u v (mem_filter.mp he).2)

theorem Through.lift (H : Through d j N) {R : Labels n}
    (lt : ∀ e ∈ R, c e < d.s (j+1))
    (keep : ∀ e ∈ R, d.band e = d.s j → e ∈ N)
    (paths : ∀ a ∈ V, ∀ b ∈ V, (edgeGraph R).Reachable a b) : Joined N V := by
  intro a ha b hb
  refine transport (paths a ha b hb) (fun u v he => ?_)
  rcases lt_or_ge (c s(u,v)) (d.s j) with lo|hi
  · exact H u v lo
  exact reach_of_mem (keep _ he (d.band_eq.mpr ⟨hi,lt _ he⟩))

theorem through_tree (hT : Bands.Greedy L.priorityKey T)
    (tree : ∀ a b, s(a,b) ∈ T → c s(a,b) < d.s j → (support N).Reachable a b) :
    Through d j N := by
  intro a b cheap
  by_cases eq : a = b
  · subst b; rfl
  have path : (edgeGraph (T ∩ d.F j)).Reachable a b := by
    rw [hT.prefix_reach _ (L.band_down j)]
    have mem : s(a,b) ∈ edgeFinset n :=
      mem_filter.mpr ⟨mem_univ _,mt Sym2.mk_isDiag_iff.mp eq⟩
    exact (edgeGraph_adj.mpr ⟨mem_filter.mpr ⟨mem,cheap⟩,eq⟩).reachable
  exact transport path (fun u v h => tree u v (mem_inter.mp h).1
    (mem_filter.mp (mem_inter.mp h).2).2)

theorem preserve_all (hT : Bands.Greedy L.priorityKey T)
    (zero : ∀ e ∈ T, c e ≤ 0 → e ∈ G)
    (step : ∀ j k : ℤ, j < k → Through d j (below d k G) →
      ∀ a b, s(a,b) ∈ T → d.band s(a,b) = d.s j → (support (below d k G)).Reachable a b) :
    Preserved d G := by
  let bad := T.filter fun e =>
    ∃ (a b : Fin n) (k : ℤ), e = s(a,b) ∧ c e < d.s k ∧ ¬(support (below d k G)).Reachable a b
  have none : ¬bad.Nonempty := by
    intro some
    obtain ⟨e,he,small⟩ := exists_min_image bad d.band some
    obtain ⟨mem,a,b,k,rfl,up,no⟩ := mem_filter.mp he
    rcases lt_or_ge 0 (c s(a,b)) with hp|hp
    · let j := d.index s(a,b)
      have band : d.band s(a,b) = d.s j := d.band_eq.mpr (d.index_spec _ hp)
      have lower : Through d j (below d k G) := by
        apply through_tree hT
        intro u v h low
        by_contra gap
        have lt := (d.band_lt.mpr low).trans_eq band.symm
        have hk := d.cheaper_band lt
        exact lt.not_ge (small _ (mem_filter.mpr ⟨h,u,v,k,rfl,hk.trans up,gap⟩))
      have jk := d.strict_price.lt_iff_lt.mp (band.symm.trans_lt (d.band_lt.mpr up))
      exact no (step j k jk lower a b mem band)
    exact no (reach_of_mem (Multiset.mem_filter.mpr ⟨zero _ mem hp,d.band_lt.mpr up⟩))
  intro j
  apply through_tree hT
  intro a b he le
  by_contra no
  exact none ⟨_,mem_filter.mpr ⟨he,a,b,j,rfl,le,no⟩⟩

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.preserve_all
