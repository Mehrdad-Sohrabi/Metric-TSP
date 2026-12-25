import RecursiveTSP.GridCharges

/-!
# Purchases of a Kruskal tree in each geometric price interval

Every strictly positive purchase has exactly one interval, even if its
cost equals a threshold. The total number of purchases in that interval
is the decrease in the actual number of components. Zero-cost purchases
are omitted throughout and change neither side of the cost bounds.
-/
noncomputable section

namespace RecursiveTSP.Price.Grid
open Finset TSPGap Classical
variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {T : Finset (Sym2 (Fin n))}
variable (d : Grid c x)

theorem exists_interval (v : ℝ) (hv : 0 < v) :
    ∃ i : ℤ, d.s i ≤ v ∧ v < d.s (i+1) := by
  have hu := zero_lt_one.trans d.hu.1
  obtain ⟨i, h₁, h₂⟩ :=
    exists_mem_Ico_zpow (div_pos hv hu) (by norm_num : (1 : ℝ) < 1.0046)
  exact ⟨i, (le_div_iff₀ hu).mp h₁, (div_lt_iff₀ hu).mp h₂⟩

def index (e : Sym2 (Fin n)) : ℤ :=
  if h : 0 < c e then (d.exists_interval (c e) h).choose else 0

theorem index_spec (e : Sym2 (Fin n)) (he : 0 < c e) :
    d.s (d.index e) ≤ c e ∧ c e < d.s (d.index e+1) := by
  rw [index, dite_eq_left he]
  exact (d.exists_interval (c e) he).choose_spec

theorem index_unique {e : Sym2 (Fin n)} {i : ℤ}
    (h₁ : d.s i ≤ c e) (h₂ : c e < d.s (i+1)) : d.index e = i := by
  obtain ⟨h₃,h₄⟩ := d.index_spec e ((d.positive i).trans_le h₁)
  rcases lt_trichotomy (d.index e) i with h | h | h
  · exact (not_lt.mpr ((d.monotone (by omega : d.index e + 1 ≤ i)).trans h₁) h₄).elim
  · exact h
  · exact (not_lt.mpr ((d.monotone (by omega : i + 1 ≤ d.index e)).trans h₃) h₂).elim

def layers (T : Finset (Sym2 (Fin n))) : Finset ℤ :=
  (T.filter (fun e => 0 < c e)).image d.index

def rank (i : ℤ) : ℝ := numComp (d.F i) - (numComp (d.F (i+1)) : ℝ)

theorem purchases (hT : IsKruskal (-c) T) (i : ℤ) :
    ((T.filter (fun e => 0 < c e)).filter (fun e => d.index e = i)) =
    (T ∩ d.F (i+1)) \ (T ∩ d.F i) := by
  ext e
  rw [mem_filter, mem_filter, mem_sdiff, mem_inter, mem_inter]
  constructor
  · rintro ⟨⟨he, hpos⟩, rfl⟩
    obtain ⟨hl, hu⟩ := d.index_spec e hpos
    exact ⟨⟨he, mem_filter.mpr ⟨subset_edgeFinset_of_isSpanningTree hT.1 he, hu⟩⟩,
      fun h => not_lt.mpr hl (mem_filter.mp h.2).2⟩
  · rintro ⟨⟨he, hh⟩, h⟩
    have hlow : d.s i ≤ c e := by
      by_contra! hlt
      exact h ⟨he, mem_filter.mpr ⟨subset_edgeFinset_of_isSpanningTree hT.1 he, hlt⟩⟩
    exact ⟨⟨he, (d.positive i).trans_le hlow⟩, d.index_unique hlow (mem_filter.mp hh).2⟩

theorem rank_eq (hT : IsKruskal (-c) T) (i : ℤ) :
    d.rank i = (((T.filter (fun e => 0 < c e)).filter (fun e => d.index e = i)).card : ℝ) := by
  have hs : T ∩ d.F i ⊆ T ∩ d.F (i+1) :=
    inter_subset_inter (Subset.refl _) (d.F_mono (by omega))
  rw [d.purchases hT, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
  unfold rank F
  rw [low_rank hT, low_rank hT]
  ring

theorem rank_credit (hT : IsKruskal (-c) T) :
    (∑ i ∈ d.layers T, d.rank i * d.s i) =
      ∑ e ∈ T.filter (fun e => 0 < c e), d.s (d.index e) := by
  have hmap : ∀ e ∈ T.filter (fun e => 0 < c e), d.index e ∈ d.layers T :=
    fun e he => mem_image_of_mem d.index he
  rw [← sum_fiberwise_of_maps_to hmap (fun e => d.s (d.index e))]
  refine sum_congr rfl (fun i _ => ?_)
  rw [d.rank_eq hT, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl (fun e he => by rw [(mem_filter.mp he).2])

/-- Equation (6), including that the claimed rank credits aggregate to
the cost range of the Kruskal tree. -/
theorem cost (hT : IsKruskal (-c) T) (hc : ∀ e, 0 ≤ c e) :
    (∑ e ∈ T, c e) / 1.0046 ≤ ∑ i ∈ d.layers T, d.rank i * d.s i ∧
    (∑ i ∈ d.layers T, d.rank i * d.s i) ≤ ∑ e ∈ T, c e := by
  have hEq : (∑ e ∈ T.filter (fun e => 0 < c e), c e) = ∑ e ∈ T, c e :=
    sum_subset (filter_subset _ _) (fun e hT' h => le_antisymm
      (le_of_not_gt (fun h' => h (mem_filter.mpr ⟨hT',h'⟩))) (hc e))
  rw [d.rank_credit hT, ← hEq]
  apply merge_credits
  · exact fun e h => (d.index_spec e (mem_filter.mp h).2).1
  · intro e h
    rw [← d.succ]
    exact (d.index_spec e (mem_filter.mp h).2).2.le

theorem layer_separates (hT : IsKruskal (-c) T) {i : ℤ} (hi : i ∈ d.layers T) :
    ∃ r v : Fin n, ¬ (edgeGraph (d.F i)).Reachable r v := by
  obtain ⟨e, he, rfl⟩ := mem_image.mp hi
  obtain ⟨het, hep⟩ := mem_filter.mp he
  by_contra! hcon
  have heq : (edgeGraph (d.F (d.index e))).Reachable = (edgeGraph T).Reachable := by
    funext r v
    exact propext (iff_of_true (hcon r v) (hT.1.2.2.preconnected r v))
  have hcount := card_add_numComp_of_isAcyclic (subset_edgeFinset_of_isSpanningTree hT.1)
    (isAcyclic_edgeGraph_of_isSpanningTree hT.1)
  rw [hT.1.2.1] at hcount
  have hn : 1 ≤ n := Fin.pos (Classical.choice hT.1.2.2.nonempty)
  have hone : numComp (low c (d.s (d.index e))) = 1 :=
    (numComp_eq_of_reachable_eq heq).trans (by omega)
  have hnum := high_rank hn hT (d.s (d.index e))
  rw [hone, Nat.cast_one, sub_self, Nat.cast_eq_zero, card_eq_zero] at hnum
  have hmem : e ∈ T.filter (fun f => d.s (d.index e) ≤ c f) :=
    mem_filter.mpr ⟨het, (d.index_spec e hep).1⟩
  rw [hnum] at hmem
  exact notMem_empty _ hmem

theorem layer_prices (hT : IsKruskal (-c) T) (hx : x ∈ subtourLP n) :
    (∑ i ∈ d.layers T, d.s i) ≤ d.H := by
  have r₀ := Classical.choice hT.1.2.2.nonempty
  refine le_trans ?_ (d.summable.sum_le_tsum (d.layers T)
    (fun i _ => mul_nonneg (d.positive i).le (defect_nonneg hx r₀ c _)))
  refine sum_le_sum (fun i hi => ?_)
  obtain ⟨r, v, hv⟩ := d.layer_separates hT hi
  exact le_mul_of_one_le_right (d.positive i).le (defect_ge_one hx hv)

end RecursiveTSP.Price.Grid
