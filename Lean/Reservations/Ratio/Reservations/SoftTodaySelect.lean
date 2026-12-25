import Reservations.SoftTodayDistances

/-!
# A stable witness set realizing the discounted score

The linear comparison uses an oriented fee for each ordered pair.
It vanishes off the corresponding soft edges. All realizations of
positive mass avoid the hard conflicts.
-/
noncomputable section
namespace Reservations.Paths.Coupling
open Finset Classical Polygon
set_option maxHeartbeats 3300000
variable {V ι : Type} [DecidableEq V] [Fintype ι]
  {W : Finset V} {G : V → V → Prop}

namespace Law
variable (A : Law V ι)

def sample (W : Finset V) (i : ι) := W.filter (fun a => A.bit a i)

omit [DecidableEq V] in
theorem choose (f : ι → ℝ) :
    ∃ i, 0 < A.w i ∧ (∑ j, A.w j * f j) ≤ f i := by
  have hn : 0 < ∑ j, A.w j := A.unit.symm ▸ zero_lt_one
  have h : ∃ i, 0 < A.w i := by
    by_contra! he
    exact hn.not_ge (sum_nonpos fun _ _ => he _)
  let S := univ.filter (fun i => 0 < A.w i)
  obtain ⟨a,ha⟩ := h
  obtain ⟨i,hi,hmax⟩ := S.exists_max_image f ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  refine ⟨i,(mem_filter.mp hi).2,?_⟩
  calc
    _ ≤ ∑ j, A.w j*f i := by
      refine sum_le_sum fun j _ => ?_
      rcases (A.nonneg j).eq_or_lt with z|h
      · rw [← z,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (hmax j (mem_filter.mpr ⟨mem_univ _,h⟩)) h.le
    _ = _ := by rw [← sum_mul,A.unit,one_mul]

omit [DecidableEq V] in
theorem sample_mass (W : Finset V) (S : V → ℝ) :
    (∑ i, A.w i * ∑ a ∈ A.sample W i, S a) = ∑ a ∈ W, mass A.w (A.bit a) * S a := by
  simp only [sample,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [mass,sum_mul]
  exact sum_congr rfl fun i _ => by split <;> simp

omit [DecidableEq V] in
theorem sample_fee (W : Finset V) (K : V → V → ℝ) :
    (∑ i, A.w i * ∑ a ∈ A.sample W i, ∑ b ∈ A.sample W i, K a b) =
      ∑ a ∈ W, ∑ b ∈ W, pair A.w (A.bit a) (A.bit b) * K a b := by
  simp only [sample,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [ite_sum_zero,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [pair,mass,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  cases he : A.bit a i <;> cases he' : A.bit b i <;> simp

omit [DecidableEq V] in
theorem forbidden {i} (hi : 0 < A.w i) {a b} (h : pair A.w (A.bit a) (A.bit b) ≤ 0)
    (ha : a ∈ A.sample W i) (hb : b ∈ A.sample W i) : False := by
  have hh := single_le_sum (s := univ)
      (f := fun j => if (A.bit a j && A.bit b j) then A.w j else 0)
      (fun j _ => by split; exact A.nonneg _; exact le_rfl) (mem_univ i)
  have hit : (A.bit a i && A.bit b i) = true := by rw [(mem_filter.mp ha).2,(mem_filter.mp hb).2]; rfl
  rw [ite_eq_left hit] at hh
  exact hi.not_ge (hh.trans h)

end Law
namespace Rates
variable (p : Rates W G)
theorem select (h : Realized W G p.x p.distance) (S : V → ℝ) (K : V → V → ℝ)
    (nn : ∀ a ∈ W, ∀ b ∈ W, 0 ≤ K a b)
    (off : ∀ a ∈ W, ∀ b ∈ W, ¬ G a b → K a b = 0)
    (H : V → V → Prop) (hz : ∀ a ∈ W, ∀ b ∈ W, H a b → G a b ∧ p.H a b = 0) :
    ∃ F ⊆ W, (∀ a ∈ F, ∀ b ∈ F, ¬H a b) ∧
    (∑ a ∈ W, p.x a * S a) - (∑ a ∈ W, ∑ b ∈ W, p.H a b * K a b) ≤
      (∑ a ∈ F, S a) - (∑ a ∈ F, ∑ b ∈ F, K a b) := by
  obtain ⟨ι,inst,A,good⟩ := h
  have pair_le (a) (ha : a ∈ W) (b) (hb : b ∈ W) (he : G a b) :
      pair A.w (A.bit a) (A.bit b) ≤ p.H a b :=
    (good.2 a ha b hb he).trans_le (p.bound ha hb he)
  let f := fun i => (∑ a ∈ A.sample W i, S a) -
    (∑ a ∈ A.sample W i, ∑ b ∈ A.sample W i, K a b)
  obtain ⟨i,hi,hmax⟩ := A.choose f
  have sub : A.sample W i ⊆ W := filter_subset _ _
  refine ⟨A.sample W i,sub,?_,le_trans ?_ hmax⟩
  · intro a ha b hb he
    obtain ⟨he,h₀⟩ := hz a (sub ha) b (sub hb) he
    exact A.forbidden hi ((pair_le _ (sub ha) _ (sub hb) he).trans_eq h₀) ha hb
  simp only [f,mul_sub,sum_sub_distrib]
  rw [A.sample_mass,A.sample_fee]
  refine sub_le_sub (sum_le_sum fun a ha => ?_) (sum_le_sum fun a ha =>
    sum_le_sum fun b hb => ?_)
  · rw [good.1 _ ha]
  by_cases h : G a b
  · exact mul_le_mul_of_nonneg_right (pair_le _ ha _ hb h) (nn _ ha _ hb)
  rw [off _ ha _ hb h,mul_zero,mul_zero]

end Rates
end Reservations.Paths.Coupling
#print axioms Reservations.Paths.Coupling.Rates.select
