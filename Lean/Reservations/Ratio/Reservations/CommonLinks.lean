import Reservations.Portions

/-!
# A simultaneous choice of the common portions

The allowed bundles consist of all labels between endpoints of an
ordinary tree adjacency, and are empty on free links and attachments.
Within the interval put the same fraction of each label in both
directions. This fills one unit whenever possible.
-/
noncomputable section
namespace Reservations.Grid
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price Column Bands.Schedules
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable {L : D.Schedules hx} {T K₀ : Finset (Label n)}

structure CommonLinks (L : D.Schedules hx) (K₀ : Finset (Label n)) where
  count : ℕ
  s : Fin count → ℝ
  π : Fin count → ℝ
  least : Fin count → Label n
  bundle : Fin count → Finset (Label n)
  mid : Finset (Fin count)
  pos : ∀ i, 0 ≤ s i
  price : ∀ i, c (least i) = s i + s i * π i
  cap : ∀ i, π i ≤ (rho:ℝ)
  tree : (∑ i, s i) = ∑ e ∈ K₀, basePrice D.u (c e)
  members : ∀ i, bundle i ⊆ edgeFinset n
  label : ∀ i, ∀ e ∈ bundle i, labelPrice c D.u e = s i ∧ c (least i) ≤ c e
  distinct : (↑(univ : Finset (Fin count)) : Set (Fin count)).PairwiseDisjoint bundle
  free : ∀ i, ∀ e ∈ pairLabels L i, ∀ j, e ∉ bundle j

namespace CommonLinks
variable (a : CommonLinks L K₀)

def lowSet (i : Fin a.count) := (a.bundle i).filter (fun e => c e < (mu:ℝ)*a.s i)
def lowMass (i : Fin a.count) := ∑ e ∈ a.lowSet i, x e
def factor (i : Fin a.count) := if a.lowMass i ≤ 1 then (1:ℝ) else (a.lowMass i)⁻¹
def portion (i : Fin a.count) (e : Label n) := if e ∈ a.lowSet i then a.factor i*x e else 0

theorem fraction (i : Fin a.count) : 0 ≤ a.factor i ∧ a.factor i ≤ 1 := by
  unfold factor
  split
  · norm_num
  rename_i h
  have h₁ := lt_of_not_ge h
  exact ⟨inv_nonneg.mpr (zero_le_one.trans h₁.le),inv_le_one_of_one_le₀ h₁.le⟩

theorem nn (i : Fin a.count) (e : Label n) : 0 ≤ a.portion i e := by
  unfold portion
  split
  · exact mul_nonneg (a.fraction i).1 (hx.1 e)
  exact le_rfl

theorem total (i : Fin a.count) :
    ∑ e, a.portion i e = min 1 (a.lowMass i) := by
  simp only [portion,← sum_filter]
  rw [show univ.filter (fun e => e ∈ a.lowSet i) = a.lowSet i by ext; simp,← mul_sum]
  change a.factor i * a.lowMass i = _
  unfold factor
  split
  · rename_i h
    rw [min_eq_right h,one_mul]
  rename_i h
  have h₁ := lt_of_not_ge h
  rw [min_eq_left h₁.le,inv_mul_cancel₀ (one_pos.trans h₁).ne']

theorem supported (i : Fin a.count) {e : Label n} (h : 0 < a.portion i e) : e ∈ a.bundle i := by
  unfold portion at h
  split at h
  · exact (mem_filter.mp (by assumption : e ∈ a.lowSet i)).1
  exact (lt_irrefl _ h).elim

theorem used (e : Label n) : (∑ i, a.portion i e) ≤ mass x e := by
  by_cases he : ∃ i, e ∈ a.lowSet i
  · obtain ⟨i,hi⟩ := he
    have h₁ := (mem_filter.mp hi).1
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · rw [portion,ite_eq_left hi,mass,ite_eq_left (a.members i h₁)]
      exact mul_le_of_le_one_left (hx.1 e) (a.fraction i).2
    · intro j _ ne
      have h₂ := disjoint_left.mp (a.distinct (mem_univ i) (mem_univ j) ne.symm) h₁
      exact le_antisymm (le_of_not_gt fun h => h₂ (a.supported j h)) (a.nn _ _)
  push Not at he
  have h : ∀ i, a.portion i e = 0 := fun i => ite_eq_right (he i)
  simp only [h,sum_const_zero,mass]
  split
  · exact hx.1 e
  exact le_rfl

def ledger : Portions L K₀ where
  count := a.count
  s := a.s
  π := a.π
  least := a.least
  mid := a.mid
  portions := a.portion
  pos := a.pos
  price := a.price
  cap := a.cap
  tree := a.tree
  nn := a.nn
  used := a.used
  each i := (a.total i).trans_le (min_le_left _ _)
  allowed i e h := a.label i e (a.supported i h)
  free i e h j := le_antisymm (le_of_not_gt fun p => a.free i e h j (a.supported j p)) (a.nn _ _)

def pathMass (i : Fin a.count) := min 1 (∑ e ∈ a.bundle i, x e)
def path := Completion.missing a.s a.pathMass

theorem lift_one (i : Fin a.count) :
    a.s i*(1-a.ledger.m i) ≤
      a.s i*(1-a.pathMass i) + ∑ e ∈ a.bundle i, latePay D e := by
  have hsub : a.lowSet i ⊆ a.bundle i := filter_subset _ _
  have he : (∑ e ∈ a.bundle i \ a.lowSet i, latePay D e) =
      a.s i*((∑ e ∈ a.bundle i, x e) - a.lowMass i) := by
    unfold lowMass
    rw [← sum_sdiff_eq_sub hsub,mul_sum]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨ha,hb⟩ := mem_sdiff.mp he
    have hm := (a.label i e ha).1
    have hle : (mu:ℝ)*a.s i ≤ c e :=
      le_of_not_gt fun lt => hb (mem_filter.mpr ⟨ha,lt⟩)
    unfold labelPrice at hm
    rw [latePay,late,hm,ite_eq_left hle]
  have exactLoss : (∑ e ∈ a.bundle i, latePay D e) =
      a.s i*((∑ e ∈ a.bundle i, x e) - a.lowMass i) := by
    rw [← he,sum_sdiff_eq_sub hsub]
    symm
    refine sub_eq_self.mpr (sum_eq_zero ?_)
    intro e he'
    obtain ⟨ha,hb⟩ := mem_filter.mp he'
    have hm := (a.label i e ha).1
    unfold labelPrice at hm
    rw [latePay,late,hm,ite_eq_right hb.not_ge,zero_mul]
  have hlow : a.lowMass i ≤ ∑ e ∈ a.bundle i, x e :=
    sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hx.1 e
  have hd : a.pathMass i - a.ledger.m i ≤ (∑ e ∈ a.bundle i, x e) - a.lowMass i := by
    have hm : a.ledger.m i = min 1 (a.lowMass i) := a.total i
    rw [hm,pathMass]
    rcases le_total (a.lowMass i) 1 with h|h
    · rw [min_eq_right h]
      exact sub_le_sub (min_le_right _ _) le_rfl
    · rw [min_eq_left h,min_eq_left (h.trans hlow)]
      linarith only [hlow]
  rw [exactLoss]
  linear_combination mul_le_mul_of_nonneg_left hd (a.pos i)

theorem restrict (hc : IsMetric c) :
    a.ledger.F ≤ a.path + missingMass c x D.u/2 := by
  have h := sum_le_sum (s := univ) (fun i _ => a.lift_one i)
  rw [sum_add_distrib,← sum_biUnion a.distinct] at h
  have hs : (univ.biUnion a.bundle) ⊆ edgeFinset n := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact a.members i hi
  have b : (∑ e ∈ univ.biUnion a.bundle, latePay D e) ≤ ∑ e ∈ edgeFinset n, latePay D e :=
    sum_le_sum_of_subset_of_nonneg hs fun _ he _ => latePay_nn hc hx he
  refine h.trans (add_le_add le_rfl (b.trans_eq ?_))
  unfold missingMass latePay
  ring

end CommonLinks
end Reservations.Grid
