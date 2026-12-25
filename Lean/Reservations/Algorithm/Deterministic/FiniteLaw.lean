module

public import Deterministic.Exposure

/-!
## Why exposing decisions works

These finite sums describe a scoring function mathematically. They need not
be enumerated by the program. A separate certificate is required for the
efficient computation of the sums specific to the sampling law.
-/

@[expose] public section

namespace Reservations.Exposure

variable {Ω α : Type} [Fintype Ω]

/-- Outcomes consistent with the decisions in the reverse prefix. -/
def fibre (d : ℕ → Ω → Bool) : List Bool → Finset Ω
  | [] => Finset.univ
  | b :: s => (fibre d s).filter (fun ω => d s.length ω = b)

theorem partition (d : ℕ → Ω → Bool) (s : List Bool) (f : Ω → ℚ) :
    ∑ ω ∈ fibre d s, f ω =
    (∑ ω ∈ fibre d (false :: s), f ω) + ∑ ω ∈ fibre d (true :: s), f ω := by
  rw [fibre, fibre, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  cases d s.length ω <;> simp

def moments (w v : Ω → ℚ) (S : Finset Ω) : Stats :=
  (∑ ω ∈ S, w ω, ∑ ω ∈ S, w ω * v ω)

omit [Fintype Ω] in
theorem moments_consistent {w : Ω → ℚ} (hw : ∀ ω, 0 ≤ w ω) (v : Ω → ℚ) (S : Finset Ω) :
    Consistent (moments w v S) := by
  refine ⟨Finset.sum_nonneg (fun ω _ => hw ω), fun h => ?_⟩
  have hz : ∀ ω ∈ S, w ω = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => hw ω)).mp h
  exact Finset.sum_eq_zero fun ω hω => by rw [hz _ hω, zero_mul]

theorem moments_splits {F : Score α} {p : α} {w v : Ω → ℚ} (hw : ∀ ω, 0 ≤ w ω)
    {d : ℕ → Ω → Bool} {k : ℕ}
    (hf : ∀ s : List Bool, s.length ≤ k → F (p, s) = moments w v (fibre d s)) :
    Splits F p k := by
  intro s hs _
  have hl := hf (false :: s) (by simpa)
  have hr := hf (true :: s) (by simpa)
  dsimp only
  rw [hl, hr, hf s hs.le]
  refine ⟨moments_consistent hw _ _, moments_consistent hw _ _, ?_⟩
  exact Prod.ext (partition d s w) (partition d s (fun ω => w ω * v ω))

/-- At the deterministic output at least one positive-weight completion
achieves the original bound. If all bits determine the outcome, that
completion is unique. -/
theorem realize {F : Score α} {count : α → ℕ} {p : α} {w v : Ω → ℚ}
    {d : ℕ → Ω → Bool} {B : ℚ} (hw : ∀ ω, 0 ≤ w ω)
    (hm : 0 < ∑ ω, w ω) (hb : ∑ ω, w ω * v ω ≤ B * ∑ ω, w ω)
    (hf : ∀ s : List Bool, s.length ≤ count p → F (p, s) = moments w v (fibre d s)) :
    (run F count p).length = count p ∧
    ∃ ω ∈ fibre d (run F count p), 0 < w ω ∧ v ω ≤ B := by
  have h0 : Meets (F (p, [])) B := by
    rw [hf [] (Nat.zero_le _), fibre]
    exact ⟨hm, hb⟩
  obtain ⟨hlen, hout⟩ := run_spec (moments_splits hw hf) h0
  rw [hf _ hlen.le] at hout
  let S := fibre d (run F count p)
  have hpos : 0 < ∑ ω ∈ S, w ω := hout.1
  have hsum : ∑ ω ∈ S, w ω * v ω ≤ B * ∑ ω ∈ S, w ω := hout.2
  refine ⟨hlen, ?_⟩
  obtain ⟨i, hi, hip⟩ : ∃ i ∈ S, 0 < w i := by
    by_contra! h
    exact hpos.not_ge (Finset.sum_nonpos h)
  by_contra! h
  have hstrict : B * ∑ ω ∈ S, w ω < ∑ ω ∈ S, w ω * v ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum (fun j hj => ?_) ⟨i, hi, ?_⟩
    · rcases (hw j).eq_or_lt with hz | hp
      · simp [← hz]
      · rw [mul_comm B]
        exact mul_le_mul_of_nonneg_left (h j hj hp).le hp.le
    · rw [mul_comm B]
      exact mul_lt_mul_of_pos_left (h i hi hip) hip
  exact hstrict.not_ge hsum

end Reservations.Exposure
