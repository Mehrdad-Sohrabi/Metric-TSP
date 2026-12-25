import Reservations.TransferPathDensity

/-!
# The sparsity bound with and without the two pivot slots

Counting ordered incidences avoids divisions by two. With the two
leading slots adjoined, each representation contributes a pair of
incidences in addition to the edges internal to the marked set.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Paths
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {R : Display V A} {p : Mask A} {a b c d e u v : A}

def count (D : System I J A) (K L : Finset A) :=
  ((K ×ˢ L).filter (fun r => D.slotRow (r.1+r.2))).card

theorem count_sum (D : System I J A) (K L : Finset A) :
    count D K L = ∑ x ∈ K, ∑ y ∈ L, if D.slotRow (x+y) then 1 else 0 := by
  rw [count,card_filter,Finset.sum_product]

theorem count_symm (D : System I J A) (K L : Finset A) :
    count D K L = count D L K := by
  rw [count_sum,count_sum,sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [add_comm]

theorem join_bound (D : System I J A) {K L : Finset A} (dis : Disjoint K L) :
    count D K K + 2 * count D K L ≤ count D (K ∪ L) (K ∪ L) := by
  have e (K₁ : Finset A) : count D (K ∪ L) K₁ = count D K K₁ + count D L K₁ := by
    rw [count_sum,sum_union dis,count_sum,count_sum]
  rw [e,count_symm D K (K ∪ L),e,count_symm D L (K ∪ L),e,count_symm D L K]
  omega

theorem marked_count (hh : D.Distinct) (K : Finset J) :
    count D (K.image D.mark) (K.image D.mark) =
      ((K ×ˢ K).filter (fun r => linked D r.1 r.2)).card := by
  rw [count_sum,card_filter,Finset.sum_product,sum_image hh.inj.injOn]
  exact sum_congr rfl fun x _ => by rw [sum_image hh.inj.injOn];rfl

theorem pivot_injective (hh : D.Distinct) (M : J) : Function.Injective (D.value M) :=
  fun _ _ e => (D.slot_unique hh e).2

theorem pivot_count (hh : D.Distinct) (M : J) (K : Finset J) :
    count D (K.image D.mark) (univ.image (D.value M)) =
      ((K ×ˢ (univ : Finset Bool)).filter (fun r => D.slotRow (D.mark r.1 + D.value M r.2))).card := by
  rw [count_sum,card_filter,Finset.sum_product,sum_image hh.inj.injOn]
  exact sum_congr rfl fun x _ => by rw [sum_image (pivot_injective hh M).injOn]

variable [Fintype I] [Fintype J] (reg : D.Regular) (hh : D.Distinct)
    {l : I → V × V} (hg : Represents l D.raw univ)
    (M : J) (K : Finset J) (hk : ∀ j ∈ K, level D j = D.ht M)
include reg hh hg hk

theorem sparse_marks (n : 2 ≤ K.card) :
    ((K ×ˢ K).filter (fun r => linked D r.1 r.2)).card + 4 ≤ 3 * K.card := by
  rw [← marked_count hh K]
  have e := card_image_of_injective K hh.inj
  rw [← e]
  apply sparse reg hh hg M
  · intro x h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact .inl ⟨j,rfl,hk _ hj⟩
  rw [e]
  exact n

theorem sparse_pivots :
    ((K ×ˢ K).filter (fun r => linked D r.1 r.2)).card +
      2 * ((K ×ˢ (univ : Finset Bool)).filter
        (fun r => D.slotRow (D.mark r.1 + D.value M r.2))).card ≤ 3*K.card + 2 := by
  let H := K.image D.mark
  let P := univ.image (D.value M)
  have dis : Disjoint H P := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,e⟩ := mem_image.mp hy
    exact hh.sep _ _ _ e.symm
  have eq : (H ∪ P).card = K.card + 2 := by
    rw [card_union_of_disjoint dis,show H.card = K.card from card_image_of_injective K hh.inj]
    unfold P
    rw [card_image_of_injective _ (pivot_injective hh M)]
    simp
  have top (x : A) (h : x ∈ H ∪ P) : TopRow D M x := by
    rcases mem_union.mp h with a|a
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp a
      exact .inl ⟨j,rfl,hk _ hj⟩
    obtain ⟨b,_,rfl⟩ := mem_image.mp a
    exact .inr ⟨b,rfl⟩
  have bound : count D (H ∪ P) (H ∪ P) + 4 ≤ 3 * (H ∪ P).card :=
    sparse reg hh hg M _ top (by omega)
  have e := join_bound D dis
  rw [← marked_count hh K,← pivot_count hh M K]
  change count D H H + 2 * count D H P ≤ _
  omega

end Reservations.Selection.System.Transfer.Paths

#print axioms Reservations.Selection.System.Transfer.Paths.sparse_pivots
