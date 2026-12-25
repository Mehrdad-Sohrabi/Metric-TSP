import Reservations.SwitchMerge

/-!
# Parity choices whose alternatives depend on earlier choices

`choose_pairs` and `choose_merged` decide every test from fixed alternatives. In §11 the
two candidate spokes of a scheduled piece are found in the current spoke forest, after
the exchanges at pieces processed before it have been made (Draft lines 4276–4327). So
their alternatives depend on those earlier choices. The downward parity argument of
`choose_pairs` does not need fixed alternatives: deciding the tests from the last index
down, the alternatives at index `i` may depend on the choices at indices above `i`
(`causal`), provided both alternatives at `i` cross its own shore exactly when the first
does, and avoid the shores of the indices above `i` (`ha`, `hb`, `horder`, for every
choice). `choose_dep` gives a choice vector `K` that follows its own alternatives and
makes every test odd.
-/
noncomputable section
namespace Reservations.Incidence
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 1600000
variable {n N : ℕ}

theorem crossings_cons' (S : Finset (Fin n)) (F : Edges n) (e : Label n) :
    crossings S (e ::ₘ F) = (if e ∈ cutEdges S then 1 else 0) + crossings S F := by
  unfold crossings
  rw [Multiset.filter_cons]
  split_ifs <;> simp [add_comm]

theorem copies_insert' (D : Finset (Fin N)) (i : Fin N) (hi : i ∉ D) (K : Fin N → Label n) :
    copies (insert i D) K = K i ::ₘ copies D K := by
  rw [← Finset.cons_eq_insert i D hi]
  simp only [copies,Finset.cons_val,Multiset.map_cons]

theorem copies_congr' (D : Finset (Fin N)) {K K' : Fin N → Label n}
    (h : ∀ j ∈ D, K j = K' j) : copies D K = copies D K' :=
  Multiset.map_congr rfl fun j hj => h j hj

/-- **Parity choices with dependent alternatives.** -/
theorem choose_dep (G : Edges n) (a b : (Fin N → Label n) → Fin N → Label n)
    (U : Fin N → Finset (Fin n)) (K₀ : Fin N → Label n)
    (causal : ∀ (F F' : Fin N → Label n) (i : Fin N), (∀ j, i < j → F j = F' j) →
      a F i = a F' i ∧ b F i = b F' i)
    (ha : ∀ F i, a F i ∈ cutEdges (U i)) (hb : ∀ F i, b F i ∉ cutEdges (U i))
    (horder : ∀ F i j, i < j → a F i ∉ cutEdges (U j) ∧ b F i ∉ cutEdges (U j)) :
    ∃ K : Fin N → Label n, (∀ i, K i = a K i ∨ K i = b K i) ∧
      ∀ i, Odd (crossings (U i) (G + copies univ K)) := by
  -- decide the suffix `{i | t ≤ i}` for every `t`, from `t = N` down
  suffices key : ∀ s : ℕ, s ≤ N → ∃ K : Fin N → Label n,
      (∀ i : Fin N, N - s ≤ i.val → K i = a K i ∨ K i = b K i) ∧
      ∀ i : Fin N, N - s ≤ i.val →
        Odd (crossings (U i) (G + copies (univ.filter fun j : Fin N => N - s ≤ j.val) K)) by
    obtain ⟨K,h1,h2⟩ := key N le_rfl
    have e : (univ.filter fun j : Fin N => N - N ≤ j.val) = univ := by
      ext j
      simp
    refine ⟨K,fun i => h1 i (by omega),fun i => ?_⟩
    have := h2 i (by omega)
    rwa [e] at this
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨K₀,fun i hi => absurd hi (by omega),fun i hi => absurd hi (by omega)⟩
  | succ s ih =>
    intro hs
    obtain ⟨K,h1,h2⟩ := ih (by omega)
    let i : Fin N := ⟨N - (s+1),by omega⟩
    let D := univ.filter fun j : Fin N => N - s ≤ j.val
    have hiD : i ∉ D := by
      simp only [D,mem_filter,mem_univ,true_and,i]
      omega
    have hD : (univ.filter fun j : Fin N => N - (s+1) ≤ j.val) = insert i D := by
      ext j
      simp only [D,mem_filter,mem_univ,true_and,mem_insert,i,Fin.ext_iff]
      omega
    -- the choice at `i`, from the parity of the decided suffix
    obtain ⟨k,hk,hki⟩ : ∃ k, (k = a K i ∨ k = b K i) ∧
        Odd (crossings (U i) (k ::ₘ (G + copies D K))) := by
      by_cases h : Odd (crossings (U i) (G + copies D K))
      · refine ⟨b K i,.inr rfl,?_⟩
        rw [crossings_cons',ite_eq_right_iff.mpr (fun h => absurd h (hb K i)),zero_add]
        exact h
      · refine ⟨a K i,.inl rfl,?_⟩
        rw [crossings_cons',ite_eq_left_iff.mpr (fun h => absurd (ha K i) h)]
        rw [Nat.odd_iff] at h ⊢
        omega
    let K' := Function.update K i k
    have agree : ∀ j ∈ D, K' j = K j := fun j hj =>
      Function.update_of_ne (show j ≠ i from fun e => hiD (e ▸ hj)) _ _
    have above : ∀ j, i < j → K' j = K j := fun j hj =>
      Function.update_of_ne (ne_of_gt hj) _ _
    have same_i := causal K' K i above
    have hcop : copies (univ.filter fun j : Fin N => N - (s+1) ≤ j.val) K' =
        k ::ₘ copies D K := by
      rw [hD,copies_insert' D i hiD,copies_congr' D agree]
      show Function.update K i k i ::ₘ copies D K = k ::ₘ copies D K
      rw [Function.update_self]
    refine ⟨K',fun j hj => ?_,fun j hj => ?_⟩
    · by_cases hji : j = i
      · subst hji
        show Function.update K i k i = a K' i ∨ Function.update K i k i = b K' i
        rw [Function.update_self,same_i.1,same_i.2]
        exact hk
      · have hj' : N - s ≤ j.val := by
          have : j.val ≠ N - (s+1) := fun e => hji (Fin.ext e)
          omega
        have hlt : i < j := by
          change N - (s+1) < j.val
          omega
        have cj := causal K' K j (fun l hl => above l (lt_trans hlt hl))
        rw [above j hlt,cj.1,cj.2]
        exact h1 j hj'
    · rw [hcop,Multiset.add_cons]
      by_cases hji : j = i
      · subst hji
        exact hki
      · have hj' : N - s ≤ j.val := by
          have : j.val ≠ N - (s+1) := fun e => hji (Fin.ext e)
          omega
        have hlt : i < j := by
          change N - (s+1) < j.val
          omega
        have hkj : k ∉ cutEdges (U j) := by
          rcases hk with rfl|rfl
          · exact (horder K i j hlt).1
          · exact (horder K i j hlt).2
        rw [crossings_cons',ite_eq_right_iff.mpr (fun h => absurd h hkj),zero_add]
        exact h2 j hj'

end Reservations.Incidence
