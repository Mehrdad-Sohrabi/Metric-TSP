import Reservations.WallShrink

/-! §8. A tight inner can be removed at the cost of twice its
deficit in cut excess. Iteration pays every head in a compatible
set U, as long as a point of U remains after these removals. -/
noncomputable section
namespace Reservations.WallCharge
open Finset TSPGap Admissible
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {D I U : Finset (Fin n)} {r : Fin n}

theorem remove_inner (hx : x ∈ subtourLP n) (side : Side x D r I) (h : I ⊆ U)
    (off : U ⊆ Dᶜ) :
    cutSum x (U \ I) + 2 * missing x D I ≤ cutSum x U := by
  have di : Disjoint I (U \ I) := disjoint_sdiff
  have duo : Disjoint (U \ I) Uᶜ :=
    disjoint_left.mpr fun _ a b => (mem_compl.mp b) (mem_sdiff.mp a).1
  have dio : Disjoint I Uᶜ :=
    disjoint_left.mpr fun _ a b => (mem_compl.mp b) (h a)
  have ci := cut_two (x:=x) duo (show Iᶜ = (U \ I) ∪ Uᶜ by
    ext u
    simp only [mem_compl,mem_union,mem_sdiff]
    have t : u ∈ I → u ∈ U := fun hi => h hi
    tauto)
  have cr := cut_two (x:=x) dio (show (U \ I)ᶜ = I ∪ Uᶜ by
    ext u
    simp only [mem_compl,mem_union,mem_sdiff]
    tauto)
  have cu : cutSum x U = pairSum x I Uᶜ + pairSum x (U \ I) Uᶜ := by
    rw [← pairSum_union_left x _ di,union_sdiff_of_subset h,cutSum_eq_pairSum]
  have small : pairSum x I (U \ I) ≤ pairSum x I (D ∪ I)ᶜ :=
    pair_mono hx I fun v hv => mem_compl.mpr fun bad => (mem_union.mp bad).elim
      (mem_compl.mp (off (mem_sdiff.mp hv).1)) (mem_sdiff.mp hv).2
  unfold missing
  linarith only [ci,cr,cu,pairSum_comm x I (U \ I),cut_ge hx side.ne side.root,small]

variable {ι : Type} [Fintype ι] (p : ι → Fin n) (v : ι → ℝ)
  (F : Finset (Finset (Fin n)))

theorem tight_cap (hx : x ∈ subtourLP n) (hr : r ∉ D) (lo : D.Nonempty)
    (hi : cutSum x D ≤ 4) (sides : ∀ I ∈ F, Side x D r I)
    (U : Finset (Fin n)) (off : U ⊆ Dᶜ)
    (left : ∃ u ∈ U, ∀ I ∈ F, I ⊆ U → u ∉ I)
    (tight : ∀ j, v j ≠ 0 → p j ∈ U →
      ∃ I ∈ F, p j ∈ I ∧ missing x D I = weight p v I ∧ I ⊆ U) :
    weight p v U ≤ (cutSum x U - 2) / 2 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    obtain ⟨u,hu,free⟩ := left
    let G := F.filter fun I => missing x D I = weight p v I ∧ I ⊆ U
    by_cases ex : G.Nonempty
    swap
    · obtain ⟨d,hd⟩ := lo
      have ge := cut_ge hx ⟨u,hu⟩ (r:=d) (fun hm => (mem_compl.mp (off hm)) hd)
      have z : weight p v U = 0 := by
        apply sum_eq_zero
        intro j hj
        by_contra h
        obtain ⟨I,hI,_,eq,sub⟩ := tight j h (mem_filter.mp hj).2
        exact ex ⟨I,mem_filter.mpr ⟨hI,eq,sub⟩⟩
      linarith only [z,ge]
    obtain ⟨I,hI,great⟩ := G.exists_max_image Finset.card ex
    obtain ⟨mem,eq,sub⟩ := mem_filter.mp hI
    have side := sides I mem
    have s : U \ I ⊂ U := by
      obtain ⟨a,ha⟩ := side.ne
      exact ⟨sdiff_subset,fun bad => (mem_sdiff.mp (bad (sub ha))).2 ha⟩
    have rem : weight p v (U \ I) ≤ (cutSum x (U \ I) - 2) / 2 := by
      refine ih _ s (s.1.trans off) ⟨u,mem_sdiff.mpr ⟨hu,free I mem sub⟩,?_⟩ ?_
      · exact fun J hj sj => free J hj (sj.trans s.1)
      intro j pos hj
      obtain ⟨pU,pI⟩ := mem_sdiff.mp hj
      obtain ⟨J,hJ,hit,exactJ,sJ⟩ := tight j pos pU
      refine ⟨J,hJ,hit,exactJ,?_⟩
      rcases laminar hx hr hi side (sides J hJ) with a|a|a
      · have same := eq_of_subset_of_card_le a
          (great J (mem_filter.mpr ⟨hJ,exactJ,sJ⟩))
        exact (pI (same.symm ▸ hit)).elim
      · exact (pI (a hit)).elim
      exact fun _ t => mem_sdiff.mpr ⟨sJ t,disjoint_left.mp a.symm t⟩
    have split := weight_add p v (disjoint_sdiff : Disjoint I (U \ I))
    rw [union_sdiff_of_subset sub] at split
    linarith only [remove_inner hx side sub off,eq,split,rem]

end Reservations.WallCharge
#print axioms Reservations.WallCharge.tight_cap
