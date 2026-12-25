import Reservations.PathSupply

/-!
# Integrating the two simultaneous ranks
The layer argument applies at arbitrary real heights and uses a
uniform shortfall for the whole block, even when the set of counted
terminals changes from one level to the next.
-/
noncomputable section
namespace Reservations.Paths.Graphic
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 2000000

variable {m : ℕ} {F H A T B S : Labels m} {h z b d : Vec m}
  {ι : Type*} {ℓ α β C k fee : ℝ}

def count (M : Finset ι) (u : ι → ℝ) (t : ℝ) := ((M.filter fun i => t ≤ u i).card:ℝ)

theorem layer_count {E : Finset ι} {u : ι → ℝ} {D : Finset ℝ} {w : ℝ → ℝ}
    (hs : ∀ s ∈ D, (∑ t ∈ D, if t ≤ s then w t else 0) = s)
    (he : ∀ i ∈ E, u i ∈ D) :
    (∑ t ∈ D, w t * count E u t) = ∑ i ∈ E, u i := by
  have hh t : count E u t = ∑ i ∈ E, if t ≤ u i then (1:ℝ) else 0 := by
    rw [count,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [hh,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  conv_rhs => rw [← hs _ (he i hi)]
  refine sum_congr rfl fun t _ => ?_
  split <;> simp

theorem levels (_hℓ : 0 ≤ ℓ) (D : Finset ℝ) (hall : ℓ ∈ D) (hd : ∀ t ∈ D, 0 ≤ t ∧ t ≤ ℓ) :
    ∃ w : ℝ → ℝ, (∀ t ∈ D, 0 ≤ w t) ∧ (∀ t ∈ D, t ≤ 0 → w t = 0) ∧
      (∑ t ∈ D, w t) = ℓ ∧ ∀ s ∈ D, (∑ t ∈ D, if t ≤ s then w t else 0) = s := by
  obtain ⟨w,hw,ht⟩ := finite_layers D (fun t h => (hd t h).1)
  refine ⟨w,hw,?_,?_,ht⟩
  · intro t h he
    have hh := single_le_sum (s := D) (f := fun b => if b ≤ t then w b else 0)
      (fun b hb => by split; exact hw b hb; exact le_rfl) h
    rw [ite_eq_left le_rfl,ht _ h] at hh
    exact le_antisymm (hh.trans he) (hw t h)
  · exact (sum_congr rfl (fun t h => (ite_eq_left (e := (0:ℝ)) (t := w t)
      (hd t h).2).symm)).trans (ht ℓ hall)

namespace Twins
variable (g : Twins F H S B h A T)
include g

theorem integrate (M : Finset ι) (u : ι → ℝ) (hl : 0 ≤ ℓ)
    (hu : ∀ i ∈ M, 0 ≤ u i ∧ u i ≤ ℓ) (hh : ∀ e ∈ B, 0 ≤ h e ∧ h e ≤ ℓ)
    (hp : ∀ t, 0 < t → t ≤ ℓ → k*count M u t ≤
      α*rank H (above B h t)+β*rank (H ∪ S) (above B h t)+fee) :
    k*(∑ i ∈ M, u i) ≤ integrated A T B h α β + ℓ*fee := by
  let D := insert ℓ (M.image u ∪ B.image h)
  have hd t (ht : t ∈ D) : 0 ≤ t ∧ t ≤ ℓ := by
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨hl,le_rfl⟩
    rcases mem_union.mp ht with he|he
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact hu _ hi
    obtain ⟨e,he₁,rfl⟩ := mem_image.mp he
    exact hh _ he₁
  obtain ⟨w,hw,hzero,hall,hs⟩ := levels hl D (mem_insert_self _ _) hd
  have h₁ := layer_count (E := M) (u := u) hs (fun _ hi =>
    mem_insert_of_mem (mem_union.mpr (.inl (mem_image_of_mem _ hi))))
  have hin e (he : e ∈ B) : h e ∈ D :=
    mem_insert_of_mem (mem_union.mpr (.inr (mem_image_of_mem _ he)))
  have h₂ (P : Labels m) := layer_count (E := P ∩ B) (u := h) hs
    (fun _ he => hin _ (mem_inter.mp he).2)
  rw [integrated,← h₁,← h₂ A,← h₂ T,← hall]
  rw [sum_mul,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  rcases le_or_gt t 0 with he|he
  · simp [hzero _ ht he]
  have hb := hp t he (hd t ht).2
  rw [← g.rank_B,← g.rank_S] at hb
  change k*count M u t ≤ α*count (A ∩ B) h t+β*count (T ∩ B) h t+fee at hb
  linear_combination mul_le_mul_of_nonneg_left hb (hw _ ht)

end Twins
end Reservations.Paths.Graphic
