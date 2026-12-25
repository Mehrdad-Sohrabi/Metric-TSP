import RecursiveTSP.Geometry

/-!
# Exterior exclusions for a marked pair

The forbidden boundary labels are the union of the contributions of
all qualifying shores. Those shores form a chain, so their union costs
no more than the contribution of its largest member.
-/

namespace RecursiveTSP.Geometry
open Finset TSPGap

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : Fin n}
  {A B S T U V : Finset (Fin n)}

/-- The two types of shores in the exclusion rule of Appendix B.2. -/
structure Exclusion (x : Sym2 (Fin n) → ℝ) (A U V S : Finset (Fin n)) : Prop where
  nonempty : S.Nonempty
  strict : S ⊂ U
  kind : S = A ∨ (cutSum x S ≤ 2.00025 ∧ 0.991375 ≤ pairSum x S V)

private theorem proper (h : r ∉ A) : A ≠ univ :=
  fun he => h (by rw [he]; exact mem_univ _)

theorem Exclusion.mass (hs : Exclusion x A U V S)
    (hx : x ∈ subtourLP n) (h : Marked x r A B) (hv : Extremal x r B A V) :
    0.991375 ≤ pairSum x S V := by
  rcases hs.kind with he | hk
  · subst S
    linarith only [h.mass hx, mass_mono hx (Subset.rfl : A ⊆ A) hv.inside]
  · exact hk.2

theorem Exclusion.bound (hs : Exclusion x A U V S) (h : Marked x r A B) :
    cutSum x S ≤ 2.003 := by
  rcases hs.kind with he | hk
  · rw [he]; exact h.bound₁
  · linarith [hk.1]

theorem extremal_mass_upper (hx : x ∈ subtourLP n) (h : Marked x r A B)
    (hu : Extremal x r A B U) (hv : Extremal x r B A V) :
    pairSum x U V ≤ 1.003 := by
  have hm := hx.2.2 (U ∪ V) ((h.left.mono hu.inside).mono subset_union_left)
    (proper (r := r) (by simp [hu.root,hv.root]))
  linarith [hu.bound h, hv.bound h.flip, cutSum_add_cutSum_of_disjoint x
    (extremal_disjoint hx h hu hv)]

theorem exclusion_chain (hx : x ∈ subtourLP n) (h : Marked x r A B)
    (hu : Extremal x r A B U) (hv : Extremal x r B A V)
    (hs : Exclusion x A U V S) (ht : Exclusion x A U V T) :
    S ⊆ T ∨ T ⊆ S := by
  have hd := extremal_disjoint hx h hu hv
  have hsub : S ∪ T ⊆ U := union_subset hs.strict.1 ht.strict.1
  have hvc : V ⊆ (S ∪ T)ᶜ := fun _ a => mem_compl.mpr fun b =>
    disjoint_left.mp hd (hsub b) a
  have heq : pairSum x (S ∪ T) V + pairSum x (S ∩ T) V =
      pairSum x S V + pairSum x T V := sum_union_inter
  apply comparable hx (hs.bound h) (ht.bound h)
    (proper (r := r) fun hz => hu.root (hs.strict.1 hz))
    (proper (r := r) fun hz => hu.root (ht.strict.1 hz))
  linarith only [heq, hs.mass hx h hv, ht.mass hx h hv,
    mass_mono hx hsub (Subset.rfl : V ⊆ V), extremal_mass_upper hx h hu hv,
    mass_mono hx (Subset.rfl : S ∩ T ⊆ S ∩ T) hvc]

private theorem split_exterior (x : Sym2 (Fin n) → ℝ) (hs : S ⊆ U) (hd : Disjoint U V) :
    cutSum x S = pairSum x S (U \ S) + (pairSum x S V + pairSum x S (U ∪ V)ᶜ) := by
  have hp : Sᶜ = (U \ S) ∪ (V ∪ (U ∪ V)ᶜ) := by
    ext v
    have h₁ : v ∈ S → v ∈ U := fun hv => hs hv
    have h₂ : v ∈ U → v ∈ V → False := fun a b => disjoint_left.mp hd a b
    simp only [mem_compl,mem_union,mem_sdiff]
    tauto
  have hp₁ : Disjoint (U \ S) (V ∪ (U ∪ V)ᶜ) := by
    refine disjoint_left.mpr fun v hv hw => ?_
    have hvu := (mem_sdiff.mp hv).1
    rcases mem_union.mp hw with h | h
    · exact disjoint_left.mp hd hvu h
    · exact (mem_compl.mp h) (mem_union_left _ hvu)
  have hp₂ : Disjoint V (U ∪ V)ᶜ := disjoint_left.mpr fun v hv hw =>
    (mem_compl.mp hw) (mem_union_right _ hv)
  rw [cutSum_eq_pairSum, hp, pairSum_union_right x S hp₁, pairSum_union_right x S hp₂]

/-- For the child case, the bound is 0.010125. For a small shore it is 0.010375. -/
theorem exclusion_outside (hx : x ∈ subtourLP n) (h : Marked x r A B)
    (hu : Extremal x r A B U) (hv : Extremal x r B A V) (hs : Exclusion x A U V S) :
    pairSum x S (U ∪ V)ᶜ ≤ 0.010375 := by
  have he := split_exterior x hs.strict.1 (extremal_disjoint hx h hu hv)
  have hsmall : IsNearMinCut x 0.003 S :=
    ⟨hs.nonempty, proper (r := r) fun hz => hu.root (hs.strict.1 hz),
      by linarith [hs.bound h]⟩
  have hpart := sdiff_nonempty.mpr hs.strict.2
  rcases hs.kind with heq | hk
  · subst S
    have hU : IsNearMinCut x 0.00025 U := by
      refine ⟨h.left.mono hu.inside, proper hu.root, ?_⟩
      rcases hu.same_or_small with hu' | hu'
      · exact (hs.strict.2 (by rw [hu'])).elim
      · linarith
    have hi := le_pairSum_of_subset hx hsmall hU hs.strict.1 hpart
    linarith only [hi, he, h.bound₁, h.joint, hx.2.2 B h.right (proper h.root₂),
      cutSum_add_cutSum_of_disjoint x h.sep, mass_mono hx (Subset.rfl : A ⊆ A) hv.inside]
  · have hU : IsNearMinCut x 0.003 U :=
      ⟨h.left.mono hu.inside, proper hu.root, by linarith [hu.bound h]⟩
    have hi := le_pairSum_of_subset hx hsmall hU hs.strict.1 hpart
    linarith only [he, hi, hk.1, hk.2]

/-- The boundary labels with their inner endpoint on the U side. -/
def side (U V : Finset (Fin n)) := betweenEdges U (U ∪ V)ᶜ

/-- The full set of prohibited labels from one side, with no arbitrary choice of a shore. -/
noncomputable def banned (x : Sym2 (Fin n) → ℝ) (A U V : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) := by
  classical
  exact univ.filter fun e => ∃ S, Exclusion x A U V S ∧ e ∈ betweenEdges S (U ∪ V)ᶜ

theorem mem_banned {e : Sym2 (Fin n)} : e ∈ banned x A U V ↔
    ∃ S, Exclusion x A U V S ∧ e ∈ betweenEdges S (U ∪ V)ᶜ := by
  classical
  simp only [banned, mem_filter, mem_univ, true_and]

private theorem between_mono (hs : S ⊆ U) :
    betweenEdges S V ⊆ betweenEdges U V := by
  intro e he
  obtain ⟨_, u, hu, v, hv, he⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_univ _, u, hs hu, v, hv, he⟩

theorem banned_subset : banned x A U V ⊆ side U V := by
  intro e he
  obtain ⟨S, hs, he⟩ := mem_banned.mp he
  exact between_mono hs.strict.1 he

theorem banned_mass (hx : x ∈ subtourLP n) (h : Marked x r A B)
    (hu : Extremal x r A B U) (hv : Extremal x r B A V) :
    (∑ e ∈ banned x A U V, x e) ≤ 0.010375 := by
  by_cases hex : ∃ S, Exclusion x A U V S
  · obtain ⟨S, hs, hmax⟩ := chain_max (fun a b => exclusion_chain hx h hu hv a b) hex
    have hsub : banned x A U V ⊆ betweenEdges S (U ∪ V)ᶜ := by
      intro e he
      obtain ⟨T, ht, he⟩ := mem_banned.mp he
      exact between_mono (hmax T ht) he
    have hd : Disjoint S (U ∪ V)ᶜ := disjoint_left.mpr fun z hz hw =>
      (mem_compl.mp hw) (mem_union_left _ (hs.strict.1 hz))
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hx.1 e)).trans ?_
    rw [sum_betweenEdges x hd]
    exact exclusion_outside hx h hu hv hs
  · have h₀ : banned x A U V = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨S, hs, _⟩ := mem_banned.mp he
      exact hex ⟨S,hs⟩
    rw [h₀, sum_empty]
    norm_num

theorem side_mass (hx : x ∈ subtourLP n) (h : Marked x r A B)
    (hu : Extremal x r A B U) (hv : Extremal x r B A V) :
    (∑ e ∈ side U V, x e) ≤ 1.01 := by
  have hd : Disjoint U (U ∪ V)ᶜ := disjoint_left.mpr fun z hz hw =>
    (mem_compl.mp hw) (mem_union_left _ hz)
  rw [side,sum_betweenEdges x hd]
  exact exterior_side hx h hu hv

theorem side_partition (U V : Finset (Fin n)) : side U V ∪ side V U = cutEdges (U ∪ V) := by
  unfold side
  rw [union_comm V U, cutEdges_eq_betweenEdges]
  ext e
  simp only [mem_union, betweenEdges, mem_filter, mem_univ, true_and]
  constructor
  · rintro (⟨u, hu, t⟩ | ⟨u, hu, t⟩)
    · exact ⟨u, Or.inl hu, t⟩
    · exact ⟨u, Or.inr hu, t⟩
  · rintro ⟨u, hu | hu, t⟩
    · exact Or.inl ⟨u, hu, t⟩
    · exact Or.inr ⟨u, hu, t⟩

theorem side_disjoint (hd : Disjoint U V) : Disjoint (side U V) (side V U) := by
  refine disjoint_left.mpr fun e he hf => ?_
  obtain ⟨_, u, hu, v, hv, he⟩ := mem_filter.mp he
  obtain ⟨_, a, ha, b, hb, hf⟩ := mem_filter.mp hf
  rcases Sym2.eq_iff.mp (he.symm.trans hf) with h | h
  · exact disjoint_left.mp hd (h.1 ▸ hu) ha
  · exact (mem_compl.mp hb) (mem_union_right _ (h.1 ▸ hu))

/-- The complete set D of excluded exterior labels. -/
noncomputable def exclusions (x : Sym2 (Fin n) → ℝ) (A B U V : Finset (Fin n)) :=
  banned x A U V ∪ banned x B V U

theorem exclusions_inter (hd : Disjoint U V) :
    exclusions x A B U V ∩ side U V = banned x A U V := by
  ext e
  simp only [exclusions, mem_union, mem_inter]
  refine ⟨?_, fun he => ⟨Or.inl he, banned_subset he⟩⟩
  rintro ⟨ha | hb, hs⟩
  · exact ha
  · exact (disjoint_left.mp (side_disjoint hd) hs (banned_subset hb)).elim

/-- All the deterministic hypotheses of the exterior-pair lemma on W = U ∪ V. -/
structure ExteriorData (x : Sym2 (Fin n) → ℝ) (r : Fin n) (W : Finset (Fin n))
    (L R D : Finset (Sym2 (Fin n))) : Prop where
  nonempty : W.Nonempty
  root : r ∉ W
  cut : cutSum x W ≤ 2.02
  partition : L ∪ R = cutEdges W
  disjoint : Disjoint L R
  left : (∑ e ∈ L, x e) ≤ 1.01
  right : (∑ e ∈ R, x e) ≤ 1.01
  subset : D ⊆ cutEdges W
  total : (∑ e ∈ D, x e) ≤ 0.02075
  ban₁ : (∑ e ∈ D ∩ L, x e) ≤ 0.01075
  ban₂ : (∑ e ∈ D ∩ R, x e) ≤ 0.01075

theorem exterior_data (hx : x ∈ subtourLP n) (h : Marked x r A B)
    (hu : Extremal x r A B U) (hv : Extremal x r B A V) :
    ExteriorData x r (U ∪ V) (side U V) (side V U) (exclusions x A B U V) := by
  have hd := extremal_disjoint hx h hu hv
  have hs := side_disjoint hd
  have hl := banned_mass hx h hu hv
  have hr := banned_mass hx h.flip hv hu
  refine ⟨(h.left.mono hu.inside).mono subset_union_left, by simp [hu.root, hv.root],
    exterior_cut hx h hu hv, side_partition U V, hs, side_mass hx h hu hv,
    side_mass hx h.flip hv hu, ?_, ?_, ?_, ?_⟩
  · rw [← side_partition]
    exact union_subset_union banned_subset banned_subset
  · rw [exclusions, sum_union (Disjoint.mono banned_subset banned_subset hs)]
    linarith
  · rw [exclusions_inter hd]
    linarith
  · have he : exclusions x A B U V = exclusions x B A V U := union_comm _ _
    rw [he, exclusions_inter hd.symm]
    linarith

/-- For every marked pair the two canonical chains supply an eligible exterior partition. -/
theorem exists_exterior_data (hx : x ∈ subtourLP n) (h : Marked x r A B) :
    ∃ U V, Extremal x r A B U ∧ Extremal x r B A V ∧ Disjoint U V ∧
      ExteriorData x r (U ∪ V) (side U V) (side V U) (exclusions x A B U V) := by
  obtain ⟨U, hu⟩ := extremal_exists hx h
  obtain ⟨V, hv⟩ := extremal_exists hx h.flip
  exact ⟨U, V, hu, hv, extremal_disjoint hx h hu hv, exterior_data hx h hu hv⟩

end RecursiveTSP.Geometry
