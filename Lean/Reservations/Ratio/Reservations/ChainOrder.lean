import Reservations.TwoChainAdvance
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Laying out two chains as a prefix and a suffix

At a rule (iii) wall the admissible inners form a left chain and a right chain
whose members are disjoint across (`Admissible.two_chains`). Seen on the
flexible directions, each inner is the set of directions whose opposite cell it
contains. The draft orders the flexible mass "with each left inner a prefix and
each right inner a suffix". `chain_order` constructs such an enumeration of any
finite set: sort by the number of left sets missing an element plus the number
of right sets containing it.
-/
noncomputable section
namespace Reservations.TwoChain
open Finset

/-- For a monotone map on `Fin N`, the elements below a threshold form an initial segment. -/
theorem initial_segment {N : ℕ} (h : Fin N → ℕ) (mono : Monotone h) (T : ℕ) :
    ∃ t ≤ N, ∀ i : Fin N, h i < T ↔ i.val < t := by
  by_cases hs : (univ.filter fun i : Fin N => T ≤ h i).Nonempty
  · set i₀ := (univ.filter fun i : Fin N => T ≤ h i).min' hs
    have hi₀ : T ≤ h i₀ := (mem_filter.mp ((univ.filter fun i : Fin N => T ≤ h i).min'_mem hs)).2
    refine ⟨i₀.val,i₀.isLt.le,fun i => ⟨fun hi => ?_,fun hi => ?_⟩⟩
    · by_contra hle
      push Not at hle
      have := mono (show i₀ ≤ i from hle)
      omega
    · by_contra hge
      push Not at hge
      have := (univ.filter fun i : Fin N => T ≤ h i).min'_le i (mem_filter.mpr ⟨mem_univ _,hge⟩)
      exact absurd hi (not_lt.mpr this)
  · refine ⟨N,le_rfl,fun i => ⟨fun _ => i.isLt,fun _ => ?_⟩⟩
    by_contra hge
    push Not at hge
    exact hs ⟨i,mem_filter.mpr ⟨mem_univ _,hge⟩⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The sorting key: left sets missing an element plus right sets containing it. -/
def key (𝓛 𝓡 : Finset (Finset ι)) (j : ι) : ℕ :=
  (𝓛.filter fun A => j ∉ A).card + (𝓡.filter fun B => j ∈ B).card

omit [Fintype ι] in
theorem key_left {𝓛 𝓡 : Finset (Finset ι)} (hl : IsChain (· ⊆ ·) (𝓛 : Set (Finset ι)))
    (dis : ∀ A ∈ 𝓛, ∀ B ∈ 𝓡, Disjoint A B) {A : Finset ι} (hA : A ∈ 𝓛) (j : ι) :
    j ∈ A ↔ key 𝓛 𝓡 j < (𝓛.filter fun A' => A' ⊂ A).card + 1 := by
  constructor
  · intro hj
    have r0 : (𝓡.filter fun B => j ∈ B) = ∅ := by
      refine filter_false_of_mem fun B hB hjB => ?_
      exact disjoint_left.mp (dis A hA B hB) hj hjB
    have sub : (𝓛.filter fun A' => j ∉ A') ⊆ 𝓛.filter fun A' => A' ⊂ A := by
      intro A' hA'
      obtain ⟨m,hj'⟩ := mem_filter.mp hA'
      have ne : A' ≠ A := fun e => hj' (e ▸ hj)
      rcases hl (mem_coe.mpr m) (mem_coe.mpr hA) ne with h|h
      · exact mem_filter.mpr ⟨m,ssubset_of_subset_of_ne h ne⟩
      · exact absurd (h hj) hj'
    have := card_le_card sub
    unfold key
    rw [r0,card_empty]
    omega
  · intro hk
    by_contra hj
    have sub : insert A (𝓛.filter fun A' => A' ⊂ A) ⊆ 𝓛.filter fun A' => j ∉ A' := by
      intro A' hA'
      rcases mem_insert.mp hA' with rfl|h
      · exact mem_filter.mpr ⟨hA,hj⟩
      · obtain ⟨m,hs⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨m,fun h' => hj (hs.subset h')⟩
    have notin : A ∉ 𝓛.filter fun A' => A' ⊂ A := fun h => (mem_filter.mp h).2.ne rfl
    have := card_le_card sub
    rw [card_insert_of_notMem notin] at this
    unfold key at hk
    omega

omit [Fintype ι] in
theorem key_right {𝓛 𝓡 : Finset (Finset ι)} (hr : IsChain (· ⊆ ·) (𝓡 : Set (Finset ι)))
    (dis : ∀ A ∈ 𝓛, ∀ B ∈ 𝓡, Disjoint A B) {B : Finset ι} (hB : B ∈ 𝓡) (j : ι) :
    j ∈ B ↔ 𝓛.card + (𝓡.filter fun B' => B ⊆ B').card ≤ key 𝓛 𝓡 j := by
  constructor
  · intro hj
    have l0 : (𝓛.filter fun A => j ∉ A) = 𝓛 :=
      filter_true_of_mem fun A hA hjA => disjoint_left.mp (dis A hA B hB) hjA hj
    have sub : (𝓡.filter fun B' => B ⊆ B') ⊆ 𝓡.filter fun B' => j ∈ B' := by
      intro B' hB'
      obtain ⟨m,hs⟩ := mem_filter.mp hB'
      exact mem_filter.mpr ⟨m,hs hj⟩
    have := card_le_card sub
    unfold key
    rw [l0]
    omega
  · intro hk
    by_contra hj
    have sub : (𝓡.filter fun B' => j ∈ B') ⊆ (𝓡.filter fun B' => B ⊆ B').erase B := by
      intro B' hB'
      obtain ⟨m,hj'⟩ := mem_filter.mp hB'
      have ne : B' ≠ B := fun e => hj (e ▸ hj')
      refine mem_erase.mpr ⟨ne,mem_filter.mpr ⟨m,?_⟩⟩
      rcases hr (mem_coe.mpr m) (mem_coe.mpr hB) ne with h|h
      · exact absurd (h hj') hj
      · exact h
    have self : B ∈ 𝓡.filter fun B' => B ⊆ B' := mem_filter.mpr ⟨hB,Subset.rfl⟩
    have c1 := card_le_card sub
    rw [card_erase_of_mem self] at c1
    have c2 : (𝓛.filter fun A => j ∉ A).card ≤ 𝓛.card := card_filter_le _ _
    have pos : 0 < (𝓡.filter fun B' => B ⊆ B').card := card_pos.mpr ⟨B,self⟩
    unfold key at hk
    omega

/-- Two chains of subsets, disjoint across, can be enumerated so that every left set is a
prefix and every right set is a suffix. -/
theorem chain_order (𝓛 𝓡 : Finset (Finset ι))
    (hl : IsChain (· ⊆ ·) (𝓛 : Set (Finset ι))) (hr : IsChain (· ⊆ ·) (𝓡 : Set (Finset ι)))
    (dis : ∀ A ∈ 𝓛, ∀ B ∈ 𝓡, Disjoint A B) :
    ∃ e : Fin (Fintype.card ι) ≃ ι,
      (∀ A ∈ 𝓛, ∃ t ≤ Fintype.card ι, ∀ i, e i ∈ A ↔ i.val < t) ∧
      (∀ B ∈ 𝓡, ∃ t ≤ Fintype.card ι, ∀ i, e i ∈ B ↔ t ≤ i.val) := by
  set e₀ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  set g : Fin (Fintype.card ι) → ℕ := fun i => key 𝓛 𝓡 (e₀ i)
  set σ := Tuple.sort g
  have mono : Monotone (g ∘ σ) := Tuple.monotone_sort g
  refine ⟨σ.trans e₀,fun A hA => ?_,fun B hB => ?_⟩
  · obtain ⟨t,ht,h⟩ := initial_segment (g ∘ σ) mono ((𝓛.filter fun A' => A' ⊂ A).card + 1)
    refine ⟨t,ht,fun i => ?_⟩
    rw [Equiv.trans_apply,key_left hl dis hA]
    exact h i
  · obtain ⟨t,ht,h⟩ := initial_segment (g ∘ σ) mono (𝓛.card + (𝓡.filter fun B' => B ⊆ B').card)
    refine ⟨t,ht,fun i => ?_⟩
    rw [Equiv.trans_apply,key_right hr dis hB]
    have := h i
    change key 𝓛 𝓡 (e₀ (σ i)) < _ ↔ _ at this
    omega

end Reservations.TwoChain
