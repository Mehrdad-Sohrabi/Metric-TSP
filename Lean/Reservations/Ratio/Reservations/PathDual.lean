import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Fractional packing of a finite incidence system
Only the direction needed by Section 6 is used. A target packing value
which is a lower bound on every capped cover cost is attainable. The
proof separates the compact set of possible load vectors of exactly that
size from the closed lower orthant of resource capacities.
-/
noncomputable section
namespace Reservations.Paths.Packing
open Finset Classical
set_option maxHeartbeats 1200000

variable {T R : Type} [Fintype T] [Fintype R]

def Cover (uses : T → R → Prop) (y : R → ℝ) : Prop :=
  ∀ t, 1 ≤ ∑ r, if uses t r then y r else 0

def Feasible (uses : T → R → Prop) (cap : R → ℝ) (p : T → ℝ) : Prop :=
  (∀ t, 0 ≤ p t) ∧ ∀ r, (∑ t, if uses t r then p t else 0) ≤ cap r

omit [Fintype T] in
theorem truncate {uses : T → R → Prop} {y : R → ℝ} (hn : ∀ r, 0 ≤ y r)
    (hc : Cover uses y) : Cover uses (fun r => min 1 (y r)) := by
  intro t
  by_cases h : ∃ r, uses t r ∧ 1 ≤ y r
  · obtain ⟨r,hr,h⟩ := h
    have hb (r) (_ : r ∈ univ) : 0 ≤ (if uses t r then min 1 (y r) else 0) := by
      split
      · exact le_min zero_le_one (hn _)
      · exact le_rfl
    have hh := single_le_sum hb (mem_univ r)
    rw [ite_eq_left hr,min_eq_left h] at hh
    exact hh
  refine (hc t).trans_eq (sum_congr rfl fun r _ => ?_)
  split
  · rename_i hr
    exact (min_eq_right (le_of_not_ge fun he => h ⟨r,hr,he⟩)).symm
  · rfl

def axis (r : R) (s : R) : ℝ := if r = s then 1 else 0

theorem expansion (f : StrongDual ℝ (R → ℝ)) (z : R → ℝ) :
    f z = ∑ r, z r * f (axis r) := by
  have he : z = ∑ r, z r • axis r := by
    ext s
    simp [Finset.sum_apply,axis]
  calc
    _ = f (∑ r, z r • axis r) := congrArg f he
    _ = _ := by simp [map_sum]

omit [Fintype R] in
theorem positive_functional {f : StrongDual ℝ (R → ℝ)} {u : ℝ} {cap : R → ℝ}
    (h : ∀ z ∈ Set.Iic cap, f z < u) (r : R) : 0 ≤ f (axis r) := by
  by_contra! hn
  have h₀ := h cap (Set.mem_Iic.mpr (le_refl cap))
  let k := (u-f cap)/(-f (axis r))
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr h₀.le) (neg_pos.mpr hn).le
  have he : k * (-f (axis r)) = u-f cap := div_mul_cancel₀ _ (neg_pos.mpr hn).ne'
  have hp : cap - k • axis r ≤ cap := by
    intro s
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact sub_le_self _ (mul_nonneg hk (by unfold axis; split <;> norm_num))
  have hh := h _ hp
  rw [map_sub,map_smul,smul_eq_mul] at hh
  linarith only [he,hh]

def useVector (uses : T → R → Prop) (B : ℝ) (t : T) (r : R) : ℝ :=
  if uses t r then B else 0

omit [Fintype R] in
theorem realize (uses : T → R → Prop) {B : ℝ} (hb : 0 < B)
    {z : R → ℝ} (hz : z ∈ convexHull ℝ (Set.range (useVector uses B))) :
    ∃ p : T → ℝ, (∀ t, 0 ≤ p t) ∧ (∑ t, p t) = B ∧
      ∀ r, (∑ t, if uses t r then p t else 0) = z r := by
  let L : Set (R → ℝ) := {z | ∃ p : T → ℝ, (∀ t, 0 ≤ p t) ∧ (∑ t, p t) = B ∧
      ∀ r, (∑ t, if uses t r then p t else 0) = z r}
  suffices h : convexHull ℝ (Set.range (useVector uses B)) ⊆ L from h hz
  refine convexHull_min ?_ ?_
  · rintro _ ⟨u,rfl⟩
    refine ⟨fun t => if t = u then B else 0,fun _ => ?_,by simp,?_⟩
    · dsimp; split; exacts [hb.le,le_rfl]
    · intro r
      rw [sum_eq_single u]
      · simp [useVector]
      · intro t _ ht; simp [ht]
      · simp
  · rintro z ⟨p,hp,hp',hz⟩ z' ⟨q,hq,hq',hz'⟩ a b ha hb' he
    refine ⟨fun t => a * p t + b * q t,
      fun t => add_nonneg (mul_nonneg ha (hp t)) (mul_nonneg hb' (hq t)),?_,?_⟩
    · rw [sum_add_distrib,← mul_sum,← mul_sum,hp',hq',← add_mul,he,one_mul]
    · intro r
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,← hz,← hz',mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro t _
      split <;> simp

theorem pack (uses : T → R → Prop) (cap : R → ℝ) (hn : ∀ r, 0 ≤ cap r)
    (B : ℝ) (certificate : ∀ y : R → ℝ, (∀ r, 0 ≤ y r ∧ y r ≤ 1) →
      Cover uses y → B ≤ ∑ r, cap r * y r) :
    ∃ p : T → ℝ, Feasible uses cap p ∧ B ≤ ∑ t, p t := by
  by_cases hb : 0 < B
  · let K := convexHull ℝ (Set.range (useVector uses B))
    by_cases hd : Disjoint (Set.Iic cap) K
    · obtain ⟨f,u,v,hf,hu,hg⟩ := geometric_hahn_banach_closed_compact
        (convex_Iic cap) isClosed_Iic (convex_convexHull ℝ _)
        ((Set.finite_range (useVector uses B)).isCompact_convexHull ℝ) hd
      have h₀ := hf 0 (show 0 ≤ cap from hn)
      rw [map_zero] at h₀
      have hv := h₀.trans hu
      let y := fun r => (B/v) * f (axis r)
      have hnn (r) : 0 ≤ y r := mul_nonneg (div_pos hb hv).le (positive_functional hf r)
      have hc : Cover uses y := by
        intro t
        have h := hg (useVector uses B t) (subset_convexHull ℝ _ (Set.mem_range_self t))
        have he : (∑ r, if uses t r then y r else 0) = f (useVector uses B t)/v := by
          rw [expansion,sum_div]
          refine sum_congr rfl fun r _ => ?_
          unfold useVector y
          split <;> ring
        rw [he]
        exact (one_le_div hv).mpr h.le
      have hle := certificate (fun r => min 1 (y r))
        (fun r => ⟨le_min zero_le_one (hnn _),min_le_left _ _⟩) (truncate hnn hc)
      have hcost : (∑ r, cap r * min 1 (y r)) ≤ B/v * f cap := by
        rw [expansion,mul_sum]
        refine sum_le_sum fun r _ => ?_
        refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (hn r)).trans_eq ?_
        unfold y
        ring
      have hh : B/v * f cap < B := by
        rw [div_mul_eq_mul_div,div_lt_iff₀ hv]
        exact mul_lt_mul_of_pos_left ((hf cap (Set.mem_Iic.mpr (le_refl cap))).trans hu) hb
      exact (hh.not_ge (hle.trans hcost)).elim
    obtain ⟨z,hz,hK⟩ := Set.not_disjoint_iff.mp hd
    obtain ⟨p,hp,hp',hz'⟩ := realize uses hb hK
    exact ⟨p,⟨hp,fun r => (hz' r).trans_le (hz r)⟩,hp'.ge⟩
  exact ⟨fun _ => 0,⟨fun _ => le_rfl,fun r => by simpa using hn r⟩,by simpa using le_of_not_gt hb⟩

end Reservations.Paths.Packing
