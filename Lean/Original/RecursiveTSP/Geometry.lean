import TSPGap.Uncrossing

/-!
# Marked pairs and extremal shores (Section 3.4 and Appendix B.1)

The cut computations use unordered edges and the same subtour polytope as
the deterministic branch. The separation and extremality arguments only
require a single pair of disjoint children, independent of the rest of the
hierarchy.
-/

namespace RecursiveTSP

open Finset TSPGap

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ}
  {r : Fin n} {A B S T U V : Finset (Fin n)}

/-- The bundle identity for unordered labels, with both sides expressed in terms of excesses. -/
theorem bundle_identity (x : Sym2 (Fin n) → ℝ) (hd : Disjoint A B) :
    2 * (∑ e ∈ betweenEdges A B, x e) =
      2 + (cutSum x A - 2) + (cutSum x B - 2) - (cutSum x (A ∪ B) - 2) := by
  rw [sum_betweenEdges x hd]
  linarith [cutSum_add_cutSum_of_disjoint x hd]

private theorem proper_of_disjoint (hd : Disjoint A B) (hb : B.Nonempty) : A ≠ univ := by
  obtain ⟨v, hv⟩ := hb
  intro h
  exact disjoint_left.mp hd (by rw [h]; exact mem_univ v) hv

/-- Lower bound on the total LP mass of every marked bundle. -/
theorem bundle_lower (hx : x ∈ subtourLP n) (hA : A.Nonempty) (hB : B.Nonempty)
    (hd : Disjoint A B) (hC : cutSum x (A ∪ B) ≤ 2 + 0.017) :
    0.9915 ≤ ∑ e ∈ betweenEdges A B, x e := by
  linarith [bundle_identity x hd, hx.2.2 A hA (proper_of_disjoint hd hB),
    hx.2.2 B hB (proper_of_disjoint hd.symm hA)]

namespace Geometry

/-- A marked pair of siblings. Only the local cut inequalities enter this definition. -/
structure Marked (x : Sym2 (Fin n) → ℝ) (r : Fin n) (A B : Finset (Fin n)) : Prop where
  left : A.Nonempty
  right : B.Nonempty
  sep : Disjoint A B
  root₁ : r ∉ A
  root₂ : r ∉ B
  bound₁ : cutSum x A ≤ 2.003
  bound₂ : cutSum x B ≤ 2.003
  joint : cutSum x (A ∪ B) ≤ 2.017

theorem Marked.flip (h : Marked x r A B) : Marked x r B A :=
  ⟨h.right, h.left, h.sep.symm, h.root₂, h.root₁, h.bound₂, h.bound₁, by
    rw [union_comm]; exact h.joint⟩

theorem Marked.mass (h : Marked x r A B) (hx : x ∈ subtourLP n) :
    0.9915 ≤ pairSum x A B := by
  rw [← sum_betweenEdges x h.sep]
  exact bundle_lower hx h.left h.right h.sep (by linarith [h.joint])

private theorem proper (h : r ∉ A) : A ≠ univ :=
  fun he => h (by rw [he]; exact mem_univ _)

theorem mass_mono (hx : x ∈ subtourLP n) (hA : A ⊆ U) (hB : B ⊆ V) :
    pairSum x A B ≤ pairSum x U V := by
  unfold pairSum
  calc
    _ ≤ ∑ a ∈ A, ∑ b ∈ V, x s(a,b) :=
      sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => hx.1 _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hA
      (fun _ _ _ => sum_nonneg fun _ _ => hx.1 _)

/-- Posimodularity forces comparability in the presence of a common positive interface. -/
theorem comparable (hx : x ∈ subtourLP n) (hS : cutSum x S ≤ 2.003)
    (hT : cutSum x T ≤ 2.003) (hs : S ≠ univ) (ht : T ≠ univ)
    (hbig : 0.003 < pairSum x (S ∩ T) (S ∪ T)ᶜ) : S ⊆ T ∨ T ⊆ S := by
  by_contra! h
  have h₁ := hx.2.2 (S \ T) (sdiff_nonempty.mpr h.1)
    (fun e => hs (eq_univ_of_subset_of_eq_univ sdiff_subset e))
  have h₂ := hx.2.2 (T \ S) (sdiff_nonempty.mpr h.2)
    (fun e => ht (eq_univ_of_subset_of_eq_univ sdiff_subset e))
  linarith [cutSum_posimodular_identity x S T]

/-- The oriented family of small shores with a prescribed intersection with A ∪ B. -/
structure Separator (x : Sym2 (Fin n) → ℝ) (r : Fin n) (A B S : Finset (Fin n)) : Prop where
  inside : A ⊆ S
  outside : Disjoint S B
  root : r ∉ S
  small : cutSum x S ≤ 2.00025

/-- Both types of chains in Appendix B.1 follow by applying this to the two parts of the split. -/
theorem separator_chain (hx : x ∈ subtourLP n) (hA : A.Nonempty) (hB : B.Nonempty)
    (hd : Disjoint A B) (hC : cutSum x (A ∪ B) ≤ 2.017)
    (hS : Separator x r A B S) (hT : Separator x r A B T) : S ⊆ T ∨ T ⊆ S := by
  apply comparable hx (by linarith [hS.small]) (by linarith [hT.small])
    (proper hS.root) (proper hT.root)
  have h₁ : A ⊆ S ∩ T := subset_inter hS.inside hT.inside
  have h₂ : B ⊆ (S ∪ T)ᶜ := by
    intro b hb
    exact mem_compl.mpr fun h =>
      (mem_union.mp h).elim (fun hs => disjoint_left.mp hS.outside hs hb)
        (fun ht => disjoint_left.mp hT.outside ht hb)
  have h := bundle_lower hx hA hB hd (by linarith)
  rw [sum_betweenEdges x hd] at h
  linarith [mass_mono hx h₁ h₂]

/-- A largest member of a finite chain of shores, if nonempty. -/
theorem chain_max {P : Finset (Fin n) → Prop}
    (hcomp : ∀ {S T}, P S → P T → S ⊆ T ∨ T ⊆ S) (hex : ∃ S, P S) :
    ∃ U, P U ∧ ∀ S, P S → S ⊆ U := by
  classical
  let F := univ.filter P
  obtain ⟨S, hS⟩ := hex
  have hF : F.Nonempty := ⟨S, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
  obtain ⟨U, hU, hmax⟩ := F.exists_max_image card hF
  have hp := (mem_filter.mp hU).2
  refine ⟨U, hp, fun T hT => ?_⟩
  rcases hcomp hT hp with h | h
  · exact h
  · exact (eq_of_subset_of_card_le h (hmax T (mem_filter.mpr ⟨mem_univ _, hT⟩))) ▸ Subset.rfl

/-- The fallback for an empty chain is the child itself. -/
structure Extremal (x : Sym2 (Fin n) → ℝ) (r : Fin n) (A B U : Finset (Fin n)) : Prop where
  inside : A ⊆ U
  outside : Disjoint U B
  root : r ∉ U
  same_or_small : U = A ∨ cutSum x U ≤ 2.00025
  largest : ∀ S, Separator x r A B S → S ⊆ U

theorem extremal_exists (hx : x ∈ subtourLP n) (h : Marked x r A B) :
    ∃ U, Extremal x r A B U := by
  by_cases hex : ∃ S, Separator x r A B S
  · obtain ⟨U, hU, hm⟩ :=
      chain_max (fun a b => separator_chain hx h.left h.right h.sep h.joint a b) hex
    exact ⟨U, hU.inside, hU.outside, hU.root, Or.inr hU.small, hm⟩
  · exact ⟨A, Subset.rfl, h.sep, h.root₁, Or.inl rfl, fun S hs => (hex ⟨S, hs⟩).elim⟩

theorem Extremal.bound (hU : Extremal x r A B U) (h : Marked x r A B) :
    cutSum x U ≤ 2.003 := by
  rcases hU.same_or_small with he | hsmall
  · rw [he]; exact h.bound₁
  · linarith

theorem extremal_disjoint (hx : x ∈ subtourLP n) (h : Marked x r A B)
    (hU : Extremal x r A B U) (hV : Extremal x r B A V) : Disjoint U V := by
  have hA : A ⊆ U \ V := fun a ha =>
    mem_sdiff.mpr ⟨hU.inside ha, fun hv => disjoint_left.mp hV.outside hv ha⟩
  have hB : B ⊆ V \ U := fun b hb =>
    mem_sdiff.mpr ⟨hV.inside hb, fun hu => disjoint_left.mp hU.outside hu hb⟩
  have hW := hx.2.2 (U ∪ V) ((h.left.mono hU.inside).mono subset_union_left)
    (proper (r := r) (by simp [hU.root, hV.root]))
  apply disjoint_left.mpr
  intro z hzu hzv
  have hI := hx.2.2 (U ∩ V) ⟨z, mem_inter.mpr ⟨hzu, hzv⟩⟩
    (proper (r := r) (by simp [hU.root]))
  linarith [hU.bound h, hV.bound h.flip, cutSum_submodular_identity x U V,
    h.mass hx, mass_mono hx hA hB]

private theorem side_split (x : Sym2 (Fin n) → ℝ) (hd : Disjoint U V) :
    cutSum x U = pairSum x U V + pairSum x U (U ∪ V)ᶜ := by
  have he : Uᶜ = V ∪ (U ∪ V)ᶜ := by
    ext z
    have h : z ∈ U → z ∈ V → False := fun a b => disjoint_left.mp hd a b
    simp only [mem_compl, mem_union]
    tauto
  have hd' : Disjoint V (U ∪ V)ᶜ := disjoint_left.mpr fun z hz h =>
    (mem_compl.mp h) (mem_union_right _ hz)
  rw [cutSum_eq_pairSum, he, pairSum_union_right x U hd']

theorem Extremal.excess (hU : Extremal x r A B U) (hx : x ∈ subtourLP n)
    (h : Marked x r A B) : cutSum x U - 2 - (cutSum x A - 2) / 2 ≤ 0.0015 := by
  rcases hU.same_or_small with he | ht
  · rw [he]; linarith [h.bound₁]
  · linarith [hx.2.2 A h.left (proper h.root₁)]

theorem exterior_side (hx : x ∈ subtourLP n) (h : Marked x r A B)
    (hU : Extremal x r A B U) (hV : Extremal x r B A V) :
    pairSum x U (U ∪ V)ᶜ ≤ 1.01 := by
  have hd := extremal_disjoint hx h hU hV
  linarith only [side_split x hd, mass_mono hx hU.inside hV.inside,
    hU.excess hx h, cutSum_add_cutSum_of_disjoint x h.sep, h.joint,
    hx.2.2 B h.right (proper h.root₂)]

theorem exterior_cut (hx : x ∈ subtourLP n) (h : Marked x r A B)
    (hU : Extremal x r A B U) (hV : Extremal x r B A V) :
    cutSum x (U ∪ V) ≤ 2.02 := by
  have h₁ := exterior_side hx h hU hV
  have h₂ := exterior_side hx h.flip hV hU
  rw [union_comm V U] at h₂
  rw [cutSum_eq_pairSum, pairSum_union_left x _ (extremal_disjoint hx h hU hV)]
  linarith

end Geometry
end RecursiveTSP
