import Reservations.PathTodayPolesBypass
import Reservations.PathTodaySaved

/-!
# §6.7. Exact test support for two-pole blocks

A failed test is incident to a flag. There are no flags at ordinary
vertices in the presence of the two bypasses. Thus every interior
link is tested. This argument uses no assumption about the prices.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.TwoPoles
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 2500000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H T : Labels q.final.card} (g : q.TwoPoles J)
include g

theorem tested_inside (hm : 2 ≤ (q.strings J).card) (hh : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    H ∩ q.insideLinks J ⊆ q.trialEdges T J := by
  intro e he
  obtain ⟨he,hi⟩ := mem_inter.mp he
  by_contra hn
  obtain ⟨U,hu,hg⟩ := mem_biUnion.mp (q.missed_flags g.rel.1 hh t hk (mem_sdiff.mpr ⟨he,hn⟩))
  rw [flags] at hg
  split at hg
  next hp =>
    have ho : U ∈ q.ordinary := by
      have h₁ := (mem_filter.mp hg).2
      induction e using Sym2.ind with
      | _ i j =>
        change U ∈ s(q.U i,q.U j) at h₁
        rcases Sym2.mem_iff.mp h₁ with rfl|rfl
        · exact (mem_inter.mp (q.inside_end hi).1).2
        exact (mem_inter.mp (q.inside_end hi).2).2
    exact (g.equal_contact hm hh t hk (mem_inter.mpr ⟨hu,ho⟩)).not_gt
      (hp.2.resolve_left (not_not.mpr ho))
  exact notMem_empty _ hg

theorem no_inner (hm : 2 ≤ (q.strings J).card) (hh : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    ((H ∩ q.insideLinks J) \ q.trialEdges T J).card = 0 :=
  card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr (g.tested_inside hm hh t hk))

theorem failed_bound (hm : 2 ≤ (q.strings J).card) (hh : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (H \ q.trialEdges T J).card ≤ q.cycles J + 2 := by
  have h : H \ q.trialEdges T J ⊆ H \ q.insideLinks J := by
    intro e he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨he,fun hi => hn (g.tested_inside hm hh.1 t hk (mem_inter.mpr ⟨he,hi⟩))⟩
  refine (card_le_card h).trans ?_
  rw [q.outside_count g.rel hh t hk,q.unbroken_count g.rel hh.1 t hk,g.size,g.components hh.1]
  omega

end Reservations.Bands.Region.Schedule.TwoPoles
#print axioms Reservations.Bands.Region.Schedule.TwoPoles.tested_inside
#print axioms Reservations.Bands.Region.Schedule.TwoPoles.failed_bound
