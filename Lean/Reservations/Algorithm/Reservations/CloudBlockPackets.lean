import Reservations.PathRunDispatch

/-! Route tests paid at their actual backup costs. The package retains
the selected copies, even when the same edge appears more than once. -/
noncomputable section
namespace Reservations.Grid.PriceFamily.PairRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Route Schedules
set_option maxHeartbeats 4000000
set_option maxRecDepth 8200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {H : d.Region → Edges n}
  (A : PairRun L H) (F : Reply L)

def actualKit := packets univ (A.answer F) + freeKit c

theorem assembled (h : A.Complete F) (hc : IsMetric c) :
    Clean (A.actualKit F) ∧ OddAfter 0 (A.actualKit F) ∧ Unifies (A.actualKit F) ∧
    Charge c c x (A.actualKit F) = A.charges + A.finalCharges F := by
  let p := fun R => Charge c c x (A.answer F R).packet
  have hcol : L.Collection (fun _ => c) (fun _ => c) p univ (A.answer F) := by
    refine ⟨fun R _ => ⟨⟨(A.mark R).opened,F.final R _⟩,?_⟩,fun R _ => h.1 R,h.2⟩
    dsimp only [p,Dispatch.packet]
    rw [map_add]
    exact le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg toll_pos.le (d.positive R.level).le) (Nat.cast_nonneg _))
  refine ⟨clean_add.mpr ⟨hcol.clean,free_safe _⟩,
    hcol.odd.seq (no_test _ _) hcol.free,?_,?_⟩
  · intro U hp
    obtain ⟨h₁,h₂⟩ := passed_add.mp hp
    exact all_flat d hc h₂ (fun R => (hcol.each R (mem_univ _)).routed.connect
      (h₁.part (mem_univ R)))
  rw [actualKit,map_add,free_cost,add_zero,packets,map_sum]
  simp only [Dispatch.packet,map_add,sum_add_distrib,answer]
  rfl

end Reservations.Grid.PriceFamily.PairRun
#print axioms Reservations.Grid.PriceFamily.PairRun.assembled
