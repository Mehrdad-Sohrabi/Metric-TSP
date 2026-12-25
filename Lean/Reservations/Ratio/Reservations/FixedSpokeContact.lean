import Mathlib.Tactic

/-!
# Fixing the test contact before making the spoke exchanges

For Section 11.3 of *Reservations and parity correction for metric TSP*,
fix a scheduled piece and look only at spokes through its scheduled price.
Earlier exchanges can alter the branches at this piece, but not its incident
tree spokes. If its degree d is at least two, the strict schedule forces some
good spoke at a contact outside the d feet of those tree spokes. In whatever
branch this spoke later lands, the original tree spoke at that branch then
supplies a second, different contact. For degree one the branch is unique.
Thus the test can be fixed in advance. The replaced tree spoke can still
depend on the current forest.
-/

namespace Reservations.Spokes
open Finset

/-- The spoke at a good contact can be chosen independently of the later
branch assignment. The second alternative covers the one-branch case. -/
theorem fixed_contact {σ V : Type*} [DecidableEq V]
    (spokes : Finset σ) {d : ℕ} (foot : Fin d → V)
    (contact : σ → V) (w : σ → ℝ) (good : V → Prop) {L : ℝ}
    (hd : 0 < d) (hL : 0 ≤ L) (hw : ∀ s ∈ spokes, 0 ≤ w s)
    (hcap : ∀ v, ∑ s ∈ spokes.filter (fun s => contact s = v), w s ≤ 0.367)
    (hpiece : ∀ T ⊆ spokes, (∀ s ∈ T, ¬ good (contact s)) → ∑ s ∈ T, w s ≤ 0.734 + L)
    (hsched : 0.734 * d + L < ∑ s ∈ spokes, w s) :
    ∃ s ∈ spokes, good (contact s) ∧
      ((∀ j, contact s ≠ foot j) ∨ (d = 1 ∧ ∃ t ∈ spokes, contact t ≠ contact s)) := by
  classical
  by_cases one : d = 1
  · have ex : ∃ s ∈ spokes, good (contact s) := by
      by_contra! h
      have ht := hpiece spokes Subset.rfl h
      simp only [one, Nat.cast_one, mul_one] at hsched
      exact hsched.not_ge ht
    obtain ⟨s, hs, hg⟩ := ex
    refine ⟨s, hs, hg, .inr ⟨one, ?_⟩⟩
    by_contra! h
    have h' : spokes.filter (fun t => contact t = contact s) = spokes :=
      filter_eq_self.mpr h
    have hc := hcap (contact s)
    rw [h'] at hc
    simp only [one, Nat.cast_one, mul_one] at hsched
    linarith
  · have two : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    let A := univ.image foot
    have ha : (A.card : ℝ) ≤ d := by
      exact_mod_cast (card_image_le.trans (by simp : (univ : Finset (Fin d)).card ≤ d))
    by_contra nob
    have bad : ∀ s ∈ spokes.filter (fun s => contact s ∉ A), ¬ good (contact s) := by
      intro s hs hg
      obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
      exact nob ⟨s, hs1, hg, .inl (fun j hj => hs2 (mem_image.mpr ⟨j, mem_univ _, hj.symm⟩))⟩
    have hb := hpiece _ (filter_subset _ _) bad
    have hf : ∑ s ∈ spokes.filter (fun s => contact s ∈ A), w s ≤ A.card * (0.367 : ℝ) := by
      rw [← sum_fiberwise_of_maps_to (fun s hs => (mem_filter.mp hs).2) w]
      calc
        _ ≤ ∑ _v ∈ A, (0.367 : ℝ) := sum_le_sum fun v _ =>
          le_trans (sum_le_sum_of_subset_of_nonneg
            (fun s hs => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hs).1).1,
              (mem_filter.mp hs).2⟩)
            (fun s hs _ => hw s (mem_filter.mp hs).1)) (hcap v)
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have split := sum_filter_add_sum_filter_not spokes (fun s => contact s ∈ A) w
    linarith only [ha, two, hb, hf, split, hsched]

/-- In particular, a single preselected good spoke works for every grouping
of the available spokes into branches that keeps each tree spoke in its own
branch. This uses no assumption that the branches themselves are fixed. -/
theorem all_branchings {σ V : Type*} [DecidableEq V]
    (spokes : Finset σ) {d : ℕ} (tree : Fin d → σ)
    (contact : σ → V) (w : σ → ℝ) (good : V → Prop) {L : ℝ}
    (hd : 0 < d) (hL : 0 ≤ L) (htree : ∀ j, tree j ∈ spokes)
    (hw : ∀ s ∈ spokes, 0 ≤ w s)
    (hcap : ∀ v, ∑ s ∈ spokes.filter (fun s => contact s = v), w s ≤ 0.367)
    (hpiece : ∀ T ⊆ spokes, (∀ s ∈ T, ¬ good (contact s)) → ∑ s ∈ T, w s ≤ 0.734 + L)
    (hsched : 0.734 * d + L < ∑ s ∈ spokes, w s) :
    ∃ s ∈ spokes, good (contact s) ∧ ∀ br : σ → Fin d, (∀ j, br (tree j) = j) →
       ∃ t ∈ spokes, br t = br s ∧ contact t ≠ contact s := by
  obtain ⟨s, hs, hg, h⟩ := fixed_contact spokes (fun i => contact (tree i))
    contact w good hd hL hw hcap hpiece hsched
  refine ⟨s, hs, hg, fun br hh => ?_⟩
  rcases h with a|⟨one, t, ht, neq⟩
  · exact ⟨tree (br s), htree _, hh _, (a _).symm⟩
  · exact ⟨t, ht, Fin.ext (by have := (br t).isLt; have := (br s).isLt; omega), neq⟩

end Reservations.Spokes
