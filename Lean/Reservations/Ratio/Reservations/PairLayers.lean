import Reservations.PairTransform

/-!
# Integrating the threshold comparison
All integrals are finite sums. Their support includes the two endpoints of
every occupied site interval as well as all edge prices.
-/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1100000

variable {n : ℕ} {c x : Vec n} (d : Bands c x) {a b : ℝ} {i : ℤ}

theorem weights (S : Finset ℝ) (hn : ∀ t ∈ S, 0 ≤ t) :
    ∃ w : ℝ → ℝ, (∀ t ∈ S, 0 ≤ w t) ∧ (∀ t ∈ S, t ≤ 0 → w t = 0) ∧
      ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s := by
  obtain ⟨v,hv,ht⟩ := finite_layers S hn
  have small (t) (h : t ∈ S) : v t ≤ t := by
    have hh := single_le_sum (s := S) (f := fun b => if b ≤ t then v b else 0)
      (fun b hb => by split; exact hv b hb; exact le_rfl) h
    rw [ite_eq_left le_rfl,ht _ h] at hh
    exact hh
  refine ⟨Grid.jump v d.compress,?_,?_,Grid.telescope S ht _ d.compress_zero⟩
  · intro t h
    exact sub_nonneg.mpr (d.compress_mono (sub_nonneg.mpr (small _ h)) (sub_le_self _ (hv _ h)))
  · intro t h he
    have hv' := le_antisymm ((small _ h).trans he) (hv _ h)
    simp [Grid.jump,hv']

variable {S : Finset ℝ} {w : ℝ → ℝ}

theorem layer_exchange {E : Labels n} (hs : ∀ s ∈ S,
    (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s)
    (hc : ∀ e ∈ E, c e ∈ S) (y : Vec n) :
    (∑ t ∈ S, w t * ∑ e ∈ E.filter (fun e => t ≤ c e), y e) =
      ∑ e ∈ E, d.compress (c e) * y e := by
  simp only [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [← hs _ (hc e he),sum_mul]
  refine sum_congr rfl fun t _ => ?_
  split <;> simp

theorem layer_interval (hs : ∀ s ∈ S,
    (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) :
    (∑ t ∈ S, if a < t ∧ t ≤ b then w t else 0) = d.compress b - d.compress a := by
  rw [← hs _ hb,← hs _ ha,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  split_ifs <;> grind

theorem layer_positive (hs : ∀ s ∈ S,
    (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s)
    (ha : a ∈ S) (hb : b ∈ S) (ha' : 0 ≤ a) (hb' : 0 ≤ b) :
    (∑ t ∈ S, if a < t ∧ t ≤ b then w t else 0) = max 0 (d.compress b - d.compress a) := by
  rcases le_total a b with h|h
  · rw [d.layer_interval hs ha hb h,max_eq_right (sub_nonneg.mpr (d.compress_mono ha' h))]
  · rw [max_eq_left (sub_nonpos.mpr (d.compress_mono hb' h))]
    exact sum_eq_zero fun t _ => ite_eq_right fun h' => h'.1.not_ge (h'.2.trans h)

theorem layer_charge (hs : ∀ s ∈ S,
    (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s)
    {l r a b p : ℝ} (z G : ℝ)
    (hl : l ∈ S) (hr : r ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hp : p ∈ S)
    (hl' : 0 ≤ l) (ha' : l ≤ a ∧ a ≤ r) (hb' : l ≤ b ∧ b ≤ r) (hp' : l ≤ p ∧ p ≤ r) :
    (∑ t ∈ S, w t * (if l < t ∧ t ≤ r then
      G + (if p < t ∧ t ≤ min a b then 1 else 0) - (if a < t then z else 0)
      else 0)) =
    (d.compress r - d.compress l)*G + max 0 (d.compress (min a b) - d.compress p) -
    (d.compress r - d.compress a)*z := by
  have hm : min a b ∈ S := (min_choice a b).elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
  rw [← d.layer_interval hs hl hr (ha'.1.trans ha'.2),
    ← d.layer_positive hs hp hm (hl'.trans hp'.1) (hl'.trans (le_min ha'.1 hb'.1)),
    ← d.layer_interval hs ha hr ha'.2, sum_mul,sum_mul,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  have hu := (min_le_left a b).trans ha'.2
  by_cases h : l < t ∧ t ≤ r
  · rw [ite_eq_left h,ite_eq_left h]
    simp only [h.2,and_true]
    split_ifs <;> ring
  · have h' : ¬ (p < t ∧ t ≤ min a b) := fun h' => h ⟨hp'.1.trans_lt h'.1,h'.2.trans hu⟩
    have h'' : ¬ (a < t ∧ t ≤ r) := fun h' => h ⟨ha'.1.trans_lt h'.1,h'.2⟩
    simp only [ite_eq_right h,ite_eq_right h',ite_eq_right h'',mul_zero,zero_mul,add_zero,sub_zero]

namespace Schedules
variable {d} {hx : x ∈ subtourLP n} (P : Schedules d hx) {T : Labels n}

def points := (edgeFinset n).image c ∪ univ.image P.price ∪
    univ.image (fun i => d.s ((P.site i).level+1))

theorem nonneg_points (hc : IsMetric c) : ∀ t ∈ P.points, 0 ≤ t := by
  intro t ht
  rcases mem_union.mp ht with h|h
  · rcases mem_union.mp h with h|h
    · obtain ⟨e,_,rfl⟩ := mem_image.mp h
      exact hc.nonneg _
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (d.positive _).le
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (d.positive _).le

theorem edge_point {e : Label n} (h : e ∈ edgeFinset n) : c e ∈ P.points :=
  mem_union.mpr (.inl (mem_union.mpr (.inl (mem_image_of_mem c h))))

end Schedules
end Reservations.Bands
