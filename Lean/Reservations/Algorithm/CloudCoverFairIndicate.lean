import CloudCoverFairProgram
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Reading both masks from the list of selected row numbers. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

namespace Reads
variable (h : Reads p D e B edge w r row own)
include h

theorem represented (v z : Bits) (y : Mask A)
    (he : ∀ a, y (D.raw (edge a)) = 1 ↔ a ∈ B.picked z)
    (hf : ∀ i, (∀ a, edge a ≠ i) → (y (D.raw i) = 1 ↔ 0 < amount p v (row i))) (i : I) :
    valueAt p v z (row i) = true ↔ y (D.raw i) = 1 := by
  simp only [valueAt, List.any_eq_true, h.links.mem_iff, List.mem_map, mem_toList, mem_univ,
    true_and, beq_iff_eq]
  by_cases hi : ∃ a, edge a = i
  · obtain ⟨a,rfl⟩ := hi
    have found : ∃ x, (∃ a, (((B.pos a).val,((B.box (B.src a)).val,
        (B.box (B.dst a)).val)),row (edge a)) = x) ∧ x.2.1 = (row (edge a)).1 :=
      ⟨_,⟨a,rfl⟩,rfl⟩
    rw [ite_eq_left found,he,Layout.picked,mem_filter]
    simp only [List.any_eq_true,h.links.mem_iff,List.mem_map,mem_toList,mem_univ,true_and,
      Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq]
    constructor
    · rintro ⟨_,⟨b,rfl⟩,eq,inZ⟩
      have ab : b = a := edge.injective (h.unique eq)
      subst b; exact inZ
    exact fun hz => ⟨_,⟨a,rfl⟩,rfl,hz⟩
  rw [hf _ (not_exists.mp hi)]
  split
  · next hx =>
      obtain ⟨_,⟨a,rfl⟩,eq⟩ := hx
      exact (hi ⟨a,h.unique eq⟩).elim
  simp

theorem recorded (v z : Bits) (y : Mask A)
    (he : ∀ a, y (D.raw (edge a)) = 1 ↔ a ∈ B.picked z)
    (hf : ∀ i, (∀ a, edge a ≠ i) → (y (D.raw i) = 1 ↔ 0 < amount p v (row i))) (b : Bool) (i : I) :
    (row i).1 ∈ indicated p v z b ↔
      (if b then mask D v + y else y) (D.raw i) = 1 := by
  rw [indicated,List.mem_map]
  have hm : (∃ a ∈ p.2.1.1.filter (fun r =>
      valueAt p v z r ^^ (b && eval p.1.1 v r.2.1)), a.1 = (row i).1) ↔
      (valueAt p v z (row i) ^^ (b && eval p.1.1 v (row i).2.1)) = true := by
    simp only [List.mem_filter,h.rows.mem_iff,List.mem_map,mem_toList,mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨⟨j,rfl⟩,hj⟩,eq⟩
      obtain rfl := h.unique eq
      exact hj
    exact fun hv => ⟨_,⟨⟨i,rfl⟩,hv⟩,rfl⟩
  rw [hm,h.form,h.width]
  have hu := h.represented v z y he hf i
  cases b
  · simpa using hu
  simp only [ite_true,LinearMap.add_apply,eval_query D (m:=m),Bool.true_and]
  rcases binary (y (D.raw i)) with hy|hy <;> cases e₀ : valueAt p v z (row i) <;>
    cases eval (D.n + m) v (query D i) <;> simp [e₀,hy,double_zero] at hu ⊢

end Reads
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.recorded
