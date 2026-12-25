import Reservations.PathTwinRanks

/-!
# Paying the star loss and both rank integrals
Use the increasing function (βx-C)₊ on the height filtration. This
gives the integral above C/β without adding any real integration
infrastructure or requiring the breakpoint to occur in the data.
-/
noncomputable section
namespace Reservations.Paths.Graphic
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1800000

variable {m : ℕ} {F H A T B S : Labels m} {h z b d : Vec m}

def charge (α β C x : ℝ) := α*x+C+max 0 (β*x-C)

theorem charge_eq (α β C x : ℝ) :
    charge α β C x = max ((α+β)*x) (α*x+C) := by
  unfold charge
  rcases le_total 0 (β*x-C) with h|h
  · rw [max_eq_right h,max_eq_left (by linarith)]
    ring
  rw [max_eq_left h,max_eq_right (by linarith),add_zero]

def integrated (A T B : Labels m) (h : Vec m) (α β : ℝ) :=
  α*(∑ e ∈ A ∩ B, h e) + β*(∑ e ∈ T ∩ B, h e)

namespace Twins
variable (g : Twins F H S B h A T)
include g

theorem rank_price (α C : ℝ) {β : ℝ} (hb : 0 ≤ β) :
    integrated A T B h α β + ((S \ A).card:ℝ)*C ≤
      ∑ e ∈ A ∩ B, charge α β C (h e) := by
  have hm : Monotone (fun x : ℝ => max 0 (β*x-C)) := fun _ _ h =>
    max_le_max le_rfl (sub_le_sub (mul_le_mul_of_nonneg_left h hb) le_rfl)
  have hh := order_stat (T ∩ B) (A ∩ B) h g.dominance _ hm
    (fun _ _ => le_max_left _ _) (fun _ _ => le_max_left _ _)
  have hp : (∑ e ∈ T ∩ B, (β*h e-C)) ≤ ∑ e ∈ A ∩ B, max 0 (β*h e-C) :=
    (sum_le_sum (fun _ _ => le_max_right _ _)).trans hh
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hp
  rw [integrated]
  simp only [charge,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,g.lost]
  linarith only [hp]

omit g in
theorem star_price {C : ℝ} (hz : ∀ e ∈ S, d e ≤ z e) (hc : ∀ e ∈ S, d e ≤ C) :
    ∑ e ∈ S, d e ≤ (∑ e ∈ A ∩ S, z e) + ((S \ A).card:ℝ)*C := by
  have h₁ := sum_le_sum (s := S ∩ A) fun e he => hz _ (mem_inter.mp he).1
  have h₂ := sum_le_sum (s := S \ A) fun e he => hc _ (mem_sdiff.mp he).1
  rw [sum_const,nsmul_eq_mul] at h₂
  rw [← sum_inter_add_sum_sdiff S A d,inter_comm A]
  exact add_le_add h₁ h₂

theorem supply {α β C : ℝ} (hb : 0 ≤ β)
    (hz : ∀ e ∈ F, 0 ≤ z e) (he : ∀ e ∈ B, 0 ≤ b e)
    (hd : ∀ e ∈ S, d e ≤ z e) (hc : ∀ e ∈ S, d e ≤ C)
    (hm : ∀ e ∈ B, charge α β C (h e) ≤ z e+b e) :
    integrated A T B h α β + (∑ e ∈ S, d e) ≤
      (∑ e ∈ A \ H, z e)+(∑ e ∈ B, b e) := by
  have h₁ := g.rank_price α C hb
  have h₂ := star_price (A := A) hd hc
  have h₃ := sum_le_sum (s := A ∩ B) fun e he => hm _ (mem_inter.mp he).2
  rw [sum_add_distrib] at h₃
  have h₄ := sum_le_sum_of_subset_of_nonneg (show A ∩ B ⊆ B from inter_subset_right)
    (fun e h _ => he e h)
  have hs : A ∩ S ∪ A ∩ B ⊆ A \ H := by
    intro e h
    rcases mem_union.mp h with h|h
    · exact mem_sdiff.mpr ⟨(mem_inter.mp h).1,fun ho =>
        disjoint_left.mp g.distinct ho (mem_inter.mp h).2⟩
    exact mem_sdiff.mpr ⟨(mem_inter.mp h).1,fun ho =>
      disjoint_left.mp g.HB ho (mem_inter.mp h).2⟩
  have h₅ := sum_le_sum_of_subset_of_nonneg hs
    (fun e h _ => hz _ (g.first.sub (mem_sdiff.mp h).1))
  rw [sum_union (g.SB.mono inter_subset_right inter_subset_right)] at h₅
  linarith only [h₁,h₂,h₃,h₄,h₅]

end Twins
end Reservations.Paths.Graphic
