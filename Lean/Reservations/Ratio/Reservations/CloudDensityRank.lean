import Reservations.CloudDensityPrice
import Mathlib.Data.Finset.Powerset

/-! # Successive contractions in the density argument

A ceiling for the average residual rank applies after every contraction.
The minimum inverse density supplies the corresponding lower bound for
the next contraction. No tie breaking, division by rank, or simplification
of a multigraph is necessary. -/
noncomputable section
namespace Reservations.Paths.Density
open Finset
set_option maxHeartbeats 1300000
variable {α : Type*} [DecidableEq α] {E A S : Finset α} {r : Finset α → ℝ} {l t b : ℝ}

structure RankBounds (E : Finset α) (r : Finset α → ℝ) (l b : ℝ) : Prop where
  empty : r ∅ = 0
  floor : ∀ S ⊆ E, l * S.card ≤ r S
  ceiling : ∀ S ⊆ E, r E - r S ≤ b * ((E.card:ℝ) - S.card)
  submod : ∀ S ⊆ E, ∀ T ⊆ E, r (S ∪ T) + r (S ∩ T) ≤ r S + r T

def contract (r : Finset α → ℝ) (A S : Finset α) := r (A ∪ S) - r A

theorem RankBounds.minimum (hr : RankBounds E r l b) (hne : E.Nonempty) :
    ∃ A ⊆ E, A.Nonempty ∧ ∃ t : ℝ, l ≤ t ∧ t ≤ b ∧
      t*A.card = r A ∧ ∀ S ⊆ E, t*S.card ≤ r S := by
  classical
  let F := E.powerset.filter Finset.Nonempty
  have he : E ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hne⟩
  obtain ⟨A,ha,hmin⟩ := exists_min_image F (fun S => r S / S.card) ⟨E,he⟩
  obtain ⟨hsub,hpos⟩ := mem_filter.mp ha
  have sub := mem_powerset.mp hsub
  have hp : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hpos)
  have hu := hr.ceiling ∅ (empty_subset _)
  rw [hr.empty,card_empty,Nat.cast_zero,sub_zero,sub_zero] at hu
  refine ⟨A,sub,hpos,r A / A.card,(le_div_iff₀ hp).mpr (hr.floor A sub),
    (hmin E he).trans ((div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hne))).mpr hu),
    div_mul_cancel₀ _ hp.ne',?_⟩
  intro S hs
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h,hr.empty]
  exact (le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr h))).mp
    (hmin S (mem_filter.mpr ⟨mem_powerset.mpr hs,h⟩))

theorem card_decomposition (ha : A ⊆ E) :
    ((E \ A).card:ℝ) + A.card = E.card := by
  exact_mod_cast card_sdiff_add_card_eq_card ha

theorem disjoint_from (hs : S ⊆ E \ A) : Disjoint A S :=
  disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp (hs h₂)).2 h₁

theorem RankBounds.next (hr : RankBounds E r l b) (ha : A ⊆ E) (he : t*A.card = r A)
    (hmin : ∀ S ⊆ E, t*S.card ≤ r S) : RankBounds (E \ A) (contract r A) t b := by
  constructor
  · simp [contract]
  · intro S hs
    have hu := hmin (A ∪ S) (union_subset ha (hs.trans sdiff_subset))
    rw [card_union_of_disjoint (disjoint_from hs),Nat.cast_add,mul_add,he] at hu
    unfold contract
    linarith only [hu]
  · intro S hs
    have hu := hr.ceiling (A ∪ S) (union_subset ha (hs.trans sdiff_subset))
    rw [card_union_of_disjoint (disjoint_from hs),Nat.cast_add,← card_decomposition ha] at hu
    unfold contract
    rw [union_sdiff_of_subset ha]
    linarith only [hu]
  intro S hs T ht
  have h := hr.submod _ (union_subset ha (hs.trans sdiff_subset))
    _ (union_subset ha (ht.trans sdiff_subset))
  have u : (A ∪ S) ∪ (A ∪ T) = A ∪ (S ∪ T) := by
    ext; simp only [mem_union]; tauto
  have i : (A ∪ S) ∩ (A ∪ T) = A ∪ (S ∩ T) := by
    ext; simp only [mem_union,mem_inter]; tauto
  rw [u,i] at h
  unfold contract
  linarith only [h]

structure Base (E : Finset α) (r : Finset α → ℝ) (p : α → ℝ) : Prop where
  range : ∀ e ∈ E, 0 ≤ p e ∧ p e ≤ 1
  rank_le : ∀ S ⊆ E, ∑ e ∈ S, p e ≤ r S
  full : ∑ e ∈ E, p e = r E

def extend (A : Finset α) (t : ℝ) (p : α → ℝ) (e : α) := if e ∈ A then t else p e

theorem extend_sums (A S : Finset α) (t : ℝ) (p : α → ℝ) :
    (∑ e ∈ S, extend A t p e) = t * (S ∩ A).card + ∑ e ∈ S \ A, p e := by
  rw [← sum_inter_add_sum_sdiff S A (extend A t p)]
  congr 1
  · calc
      _ = ∑ _e ∈ S ∩ A, t := sum_congr rfl fun _ h => ite_eq_left (mem_inter.mp h).2
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  exact sum_congr rfl fun _ h => ite_eq_right (mem_sdiff.mp h).2

theorem Base.join {p : α → ℝ} (hp : Base (E \ A) (contract r A) p)
    (hr : RankBounds E r l b) (ha : A ⊆ E) (he : t*A.card = r A)
    (hmin : ∀ S ⊆ E, t*S.card ≤ r S) (hn : 0 ≤ t) (ht : t ≤ 1) :
    Base E r (extend A t p) := by
  constructor
  · intro e h
    by_cases h' : e ∈ A
    · simpa [extend,h'] using And.intro hn ht
    simpa [extend,h'] using hp.range e (mem_sdiff.mpr ⟨h,h'⟩)
  · intro S hs
    rw [extend_sums]
    have hu := hp.rank_le (S \ A) (sdiff_subset_sdiff hs Subset.rfl)
    rw [contract,union_sdiff_self_eq_union,union_comm] at hu
    linarith only [hu,hr.submod S hs A ha,hmin (S ∩ A) (inter_subset_left.trans hs)]
  rw [extend_sums,inter_eq_right.mpr ha,he,hp.full,contract,union_sdiff_of_subset ha]
  linarith

end Reservations.Paths.Density
