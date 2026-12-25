import Reservations.PathPacking

/-!
# Aggregating fractional triangle charges
Triangles use three original vertex capacities and any applicable soft
edge capacities. Role-specific sums charge each middle and each
same-direction outer vertex once per triangle.
-/
noncomputable section
namespace Reservations.Paths.Polygon.Problem
open Finset Classical
set_option maxHeartbeats 1600000
variable {P : Problem}

abbrev Vertex (P : Problem) := ↥P.vertices
abbrev Soft (P : Problem) := ↥P.soft
abbrev Tri (P : Problem) := ↥P.triangles

def amount (p : P.Tri → ℝ) (r : P.Resources) :=
  ∑ t, if P.uses t r then p t else 0

def role (p : P.Tri → ℝ) (f : P.Tri → P.Vertex) (i : P.Vertex) :=
  ∑ t, if f t = i then p t else 0

theorem role_nn {p : P.Tri → ℝ} (h : Packing.Feasible P.uses P.cap p)
    (f : P.Tri → P.Vertex) (i : P.Vertex) : 0 ≤ role p f i :=
  sum_nonneg fun _ _ => by split; exact h.1 _; exact le_rfl

theorem role_formula (p : P.Tri → ℝ) (f : P.Tri → P.Vertex) (a : P.Vertex → ℝ) :
    (∑ i, role p f i * a i) = ∑ t, p t * a (f t) := by
  simp only [role,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_eq_single (f t)]
  · simp
  · intro i _ h; simp [Ne.symm h]
  · simp

theorem pair_budget {p : P.Tri → ℝ} (h : Packing.Feasible P.uses P.cap p)
    {f g : P.Tri → P.Vertex} (hf : ∀ t, P.uses t (.inl (f t)))
    (hg : ∀ t, P.uses t (.inl (g t))) (hne : ∀ t, f t ≠ g t) (i : P.Vertex) :
    role p f i + role p g i ≤ P.weight i.val := by
  refine le_trans ?_ (h.2 (.inl i))
  rw [role,role,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases h₁ : f t = i
  · subst i
    rw [ite_eq_left rfl,ite_eq_right (hne t).symm,ite_eq_left (hf t),add_zero]
  rw [ite_eq_right h₁,zero_add]
  by_cases h₂ : g t = i
  · subst i
    rw [ite_eq_left rfl,ite_eq_left (hg t)]
  rw [ite_eq_right h₂]
  split
  · exact h.1 _
  · exact le_rfl

theorem total_capacity {p : P.Tri → ℝ} (h : Packing.Feasible P.uses P.cap p) :
    3 * (∑ t, p t) ≤ P.total := by
  have hcap := sum_le_sum (s := univ) (fun i _ => h.2 (.inl i))
  rw [sum_comm] at hcap
  refine le_trans ?_ hcap
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  obtain ⟨hT,h12,h13,h23⟩ := mem_filter.mp t.property
  obtain ⟨h₁,h₂⟩ := mem_product.mp hT
  obtain ⟨h₂,h₃⟩ := mem_product.mp h₂
  let a : P.Vertex := ⟨_,h₁⟩
  let b : P.Vertex := ⟨_,h₂⟩
  let c : P.Vertex := ⟨_,h₃⟩
  change P.edge a.val b.val at h12
  change P.edge a.val c.val at h13
  change P.edge b.val c.val at h23
  have ab : a ≠ b := fun he => P.outer.1 _ ((congrArg Subtype.val he).symm ▸ h12)
  have ac : a ≠ c := fun he => P.outer.1 _ ((congrArg Subtype.val he).symm ▸ h13)
  have bc : b ≠ c := fun he => P.outer.1 _ ((congrArg Subtype.val he).symm ▸ h23)
  let A : Finset P.Vertex := {a,b,c}
  have hA : A.card = 3 := by simp [A,ab,ac,bc]
  have hh (i) (hi : i ∈ A) : P.uses t (.inl i) := by
    simp only [A,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  have hsum : 3*p t = ∑ i ∈ A, p t := by rw [sum_const,hA,nsmul_eq_mul,Nat.cast_ofNat]
  rw [hsum]
  have he : (∑ i ∈ A, p t) = ∑ i ∈ A, if P.uses t (.inl i) then p t else 0 :=
    sum_congr rfl (fun i hi => (ite_eq_left (hh i hi)).symm)
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ => by
    split
    · exact h.1 _
    · exact le_rfl

end Reservations.Paths.Polygon.Problem
