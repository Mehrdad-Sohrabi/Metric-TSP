import CloudCoverCanonicalListed
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Reach counts on the paired rows reproduce the triangular
ordering, including the tie breaking by input position. -/
noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase Paths.Graphic
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 9200

variable {n m : ℕ} {K : Type} [Fintype K] {G : Groups n (Fin m) K}
    {u : Grouped} {c : Vec n} {budget : ℝ}

namespace Record
variable (P : Record G u)

def key (i : Fin m) := P.d (i,false) + 1

theorem lo_key (i : Fin m) : (P.lowRow i).1.1 = P.key i := rfl

theorem key_injective : Function.Injective P.key :=
  fun _ _ h => (Prod.mk.inj (P.inj (Nat.add_right_cancel h))).1

theorem touches_iff (i j : Fin m) :
    touches (n,u) (P.lowRow i) (P.lowRow j) = true ↔ Follow P.A P.f i j := by
  simp only [touches,P.lo_key,P.plant_eq,P.mate_eq,Bool.and_eq_true,Bool.not_eq_true',
    beq_eq_false_iff_ne,P.key_injective.ne_iff,P.crosses_iff,Follow]
  apply and_congr_right
  intro _
  change diff (P.f (some i)) (P.A.basis.chord (.inl j)) = 1 ↔
    diff (P.f (some i)) (P.A.basis.chord (.inl j)) ≠ 0
  rcases Parity.binary (diff (P.f (some i)) (P.A.basis.chord (.inl j))) with h|h <;> simp [h]

theorem low_mem (v : LinkedRow) : v ∈ leftRows u ↔ ∃ i, P.lowRow i = v := by
  have h : Lists (leftRows u) P.lowRow := P.lefts
  simp only [h.mem_iff,List.mem_map,mem_toList,mem_univ,true_and]

theorem link_description : Describes (links (n,u)) P.key (Follow P.A P.f) := by
  have h : Lists (leftRows u) P.lowRow := P.lefts
  refine ⟨h.map (fun r => r.1.1),P.key_injective,?_⟩
  intro x y
  simp only [links,forward,List.mem_flatMap,List.mem_filter,P.low_mem,List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,_,⟨⟨j,rfl⟩,t⟩,hx,hy⟩
    obtain rfl := P.key_injective (a₁ := i) hx
    obtain rfl := P.key_injective (a₁ := j) hy
    exact (P.touches_iff _ _).mp t
  intro t
  exact ⟨_,⟨x,rfl⟩,_,⟨⟨y,rfl⟩,(P.touches_iff _ _).mpr t⟩,rfl,rfl⟩

theorem offset_eq (i : Fin m) : offset (n,u) (P.group i).val = P.index (.inl i) := by
  unfold offset
  dsimp only
  rw [P.group_id]
  change u.2.length + (flood (links (n,u)) (P.key i)).length * (leftRows u).length + _ = _
  rw [P.link_description.count]
  rfl

end Record
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.offset_eq
