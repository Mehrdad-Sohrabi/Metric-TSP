import Reservations.PathRunOrder

/-!
# Section 6.3, composing the priced opening and final reservations

The earlier incidence is now fixed by the actual higher choices.
Every local final rule receives precisely this incidence plus the
retained attachments. The resulting global tour uses the original
costs of the selected edges and the repair fees.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Route Schedules
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {H : d.Region → Edges n}

structure Reply (L : d.Schedules hx) where
  kit : d.Region → Edges n → Kit n
  final : ∀ R G, (L.localPlan R).FinalKit G (kit R G)

namespace PairRun
variable (A : PairRun L H) (F : Reply L)

def answer (R : d.Region) : Dispatch n := ⟨H R,A.kit R,F.kit R (A.earlier R)⟩

def Complete := (∀ R, Dispatch.trace univ (A.answer F) R) ∧
  OddAfter 0 (packets univ (A.answer F))

theorem generate (hc : IsMetric c) (W : Realized L T) :
    ∃ H : d.Region → Edges n, ∃ A : PairRun L H, A.Bound W ∧ A.Complete F := by
  choose K D hm ha using fun R G => L.opening_price hc (L.localPlan R) G
  let f := fun R G => Dispatch.mk G (K R G) (F.kit R (G+(K R G).1))
  have hv : ∀ R G, (L.localPlan R).Routed G (f R G).opening (f R G).forest :=
    fun R G => ⟨(hm R G).opened,F.final R _⟩
  obtain ⟨H,ht,ho⟩ := L.propagate f hv (fun _ _ => rfl) univ
  let a : PairRun L H := ⟨fun R => K R (H R),fun R => D R (H R),fun R => hm R (H R)⟩
  refine ⟨H,a,?_,fun R => ht R (mem_univ _),ho⟩
  rw [Bound,← pair_total W,paid,count,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun R _ => ?_
  dsimp only [a]
  rw [add_sub_assoc,← mul_assoc]
  exact ha R (H R)

def charges := ∑ R, Charge c c x (A.kit R)
def finalCharges := ∑ R, Charge c c x (F.kit R (A.earlier R))

theorem tour (h : A.Complete F) (hn : 3 ≤ n) (hc : IsMetric c) :
    TourAt c (A.charges + A.finalCharges F + lpCost c x / 2) := by
  let p := fun R => Charge c c x (A.answer F R).packet
  have hcol : L.Collection (fun _ => c) (fun _ => c) p univ (A.answer F) := by
    refine ⟨fun R _ => ⟨⟨(A.mark R).opened,F.final R _⟩,?_⟩,fun R _ => h.1 R,h.2⟩
    dsimp only [p,Dispatch.packet]
    rw [map_add]
    exact le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg toll_pos.le (d.positive R.level).le) (Nat.cast_nonneg _))
  have h₁ := hcol.all_tour hn hc
  simp only [Dispatch.packet,map_add,sum_add_distrib,answer] at h₁
  exact h₁

end PairRun
end Reservations.Grid.PriceFamily
#print axioms Reservations.Grid.PriceFamily.PairRun.generate
#print axioms Reservations.Grid.PriceFamily.PairRun.tour
