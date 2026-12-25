import Reservations.PathEndIntegral

/-!
# The block budget with the end deduction at the counted heights (L3(b) in the block budget)

The refined block fee `Paths.Rank.blockNeedU` charges the end deduction as a constant
`0.065 (2q - j₀ - 2a)₊` per unit height (`j₀` the unmarked heavy terminals), which
`end_allowance` can only pay with allowances of `ω ℓ` per end. The draft (lines 2598–2623)
deducts `ω₂ (2q - j - 2a)₊` at height `t` (`j` the heavy terminals uncounted at `t`) and pays it
only at the heights where the end is counted, so an end `w` needs only `ω ū_w`.

Here, for any `0 ≤ ω ≤ 0.065`:

* `markNeed_le_count`: at height `t` the need is at most `blockNeedU` with `j₀` replaced by the
  uncounted heavy terminals of the height.
* `twoEnds_count`: at least `(2q - j - 2a)₊` ends of two-terminal heavy components are counted
  at `t` (from `counted_two_ends`).
* `markNeed_le_ends`: `markNeed t ≤ blockNeedW ω + ω · count(twoEnds, ū, t)`, where
  `blockNeedW ω = blockNeedU - ω (2q - j₀ - 2a)₊` (for `q ≥ 2`) keeps only `(0.065 - ω)(2q - j₀ - 2a)₊`.
* `Orientation.marks_blockW`, `block_budgetW`, `block_budget_stopsW`: the U-versions with the fee
  `blockNeedW ω` and the extra term `ω Σ_{w ∈ twoEnds} ū_w` (via `Orientation.integrated_ends`).
* `twoEnds_first`, `firstOrd`: every two-terminal end has an ordinary usable neighbour through a
  heavy-forest edge (the first ordinary vertex of its string).
* `block_budget_ends_paid`: with `ω = 0.065` the extra term is paid by the end allowances
  `0.056(2ℓ_i + e_w)` of `ends_paid` (draft line 2621, higher deduction); `block_budget_ends_paid38`:
  with `ω = 0.038` by `0.131(2ℓ_i + e_w)/4`, the fee keeping `0.027 (2q - j₀ - 2a)₊`.
-/
noncomputable section
namespace Reservations.Paths.Rank

theorem blockIntU_shift (p k u₀ j j₀ a : ℤ) (b : Bool) :
    blockIntU p k u₀ j a b =
      blockIntU p k u₀ j₀ a b + 65*(max 0 (2*k-j-2*a) - max 0 (2*k-j₀-2*a)) := by
  unfold blockIntU
  ring

theorem blockNeedU_shift (p k u₀ j j₀ a : ℤ) (b : Bool) :
    blockNeedU p k u₀ j a b = blockNeedU p k u₀ j₀ a b +
      (if k = 1 then 0 else
        0.065*(((max 0 (2*k-j-2*a) : ℤ):ℝ) - ((max 0 (2*k-j₀-2*a) : ℤ):ℝ))) := by
  unfold blockNeedU
  by_cases hk : k = 1
  · simp only [ite_eq_left hk]
    ring
  · simp only [ite_eq_right hk]
    rw [blockIntU_shift p k u₀ j j₀ a b]
    push_cast
    ring

/-- The block fee without the part `ω (2q - j₀ - 2a)₊` of the end deduction. -/
def blockNeedW (p k u₀ j₀ a : ℤ) (b : Bool) (ω : ℝ) : ℝ :=
  blockNeedU p k u₀ j₀ a b - (if k = 1 then 0 else ω*((max 0 (2*k-j₀-2*a) : ℤ):ℝ))

theorem blockNeedW_le (p k u₀ j₀ a : ℤ) (b : Bool) {ω : ℝ} (hω : 0 ≤ ω) :
    blockNeedW p k u₀ j₀ a b ω ≤ blockNeedU p k u₀ j₀ a b := by
  unfold blockNeedW
  have h : (0:ℝ) ≤ (if k = 1 then 0 else ω*((max 0 (2*k-j₀-2*a) : ℤ):ℝ)) := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hω (by exact_mod_cast le_max_left _ _)
  linarith

end Reservations.Paths.Rank

namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H S T : Labels q.final.card} {J : Finset (Piece n)}

/-- `markNeed_leU` with the end term at the heavy terminals uncounted at the height. -/
theorem markNeed_le_count (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hk : 1 ≤ (q.heavyClasses H J).card) (ht : 3 ≤ (q.terminals J).card) (b : Bool) (t : ℝ) :
    q.markNeed H J b t ≤ Paths.Rank.blockNeedU (q.isolates J).card (q.heavyClasses H J).card
      ((q.terminals J \ q.marked J).card) ((q.uncountedHeavy J t).card) (q.spare H J) b := by
  have hum := q.unmarked_le J t
  have hut := q.uncounted_total hj hh t
  have hjle : (q.uncountedHeavy J t).card ≤ (q.uncounted J t).card := card_le_card sdiff_subset
  have ha := q.spare_nn hj hh (by omega)
  have hT : ((q.terminals J).card:ℤ) =
      (q.isolates J).card + 2*(q.heavyClasses H J).card + q.spare H J := by
    unfold spare; ring
  have par : ((q.uncounted J t).card:ℤ) = 0 →
      (((q.countedIsolates J t).card:ℤ) + q.spare H J) % 2 = 0 := by
    intro hu0
    have he : q.uncounted J t = ∅ := card_eq_zero.mp (by exact_mod_cast hu0)
    have hev := q.terminals_even hj he
    rw [Nat.even_iff] at hev
    omega
  have iso : 0 < ((q.countedIsolates J t).card:ℤ) → 4 ≤ (q.terminals J).card := by
    intro h
    obtain ⟨Y,hY⟩ := card_pos.mp (show 0 < (q.countedIsolates J t).card by exact_mod_cast h)
    exact q.isolate_four hY
  unfold markNeed
  dsimp only
  exact Paths.Rank.need_le_blockU _ _ _ _ _ _ _ _ b (by positivity) (by exact_mod_cast hum)
    le_rfl (by positivity) ha (by positivity)
    (by exact_mod_cast hjle) (by omega) (by exact_mod_cast hk) (fun _ => by omega) par
    (fun h _ => by have := iso h; omega)

/-- The two-terminal ends are marks. -/
theorem twoEnds_marked {w : Piece n} (hw : w ∈ q.twoEnds H J) : w ∈ q.marked J := by
  unfold twoEnds at hw
  obtain ⟨hw2,hnm⟩ := mem_sdiff.mp hw
  obtain ⟨K,-,hwK⟩ := mem_biUnion.mp hw2
  by_contra hm
  exact hnm (mem_sdiff.mpr ⟨(mem_inter.mp hwK).2,hm⟩)

/-- Every two-terminal end has an ordinary usable neighbour through a heavy-forest edge: the
first ordinary vertex of its string. -/
theorem twoEnds_first (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) {w : Piece n}
    (hw : w ∈ q.twoEnds H J) :
    ∃ i, (q.indexed H).Adj w i ∧ i ∈ usable R.graph J w ∧ i ∈ q.ordinary := by
  unfold twoEnds at hw
  obtain ⟨hw2,-⟩ := mem_sdiff.mp hw
  obtain ⟨K,hK,hwK⟩ := mem_biUnion.mp hw2
  obtain ⟨hKc,o,ho⟩ := mem_selected.mp (mem_filter.mp hK).1
  obtain ⟨hwK',hwT⟩ := mem_inter.mp hwK
  have hss : ({w} : Finset (Piece n)) ⊂ K := by
    refine ⟨singleton_subset_iff.mpr hwK',fun h => ?_⟩
    have hoK := h (mem_sdiff.mp ho).1
    rw [mem_singleton.mp hoK] at ho
    exact (mem_sdiff.mp ho).2 hwT
  obtain ⟨w',hw',i,-,he,-⟩ := cross_of_connected (component_connected hKc) hss
    (singleton_nonempty w)
  rw [mem_singleton.mp hw'] at he
  exact ⟨i,he,q.basis_core hj hh he,
    (q.basis_touches hh he).resolve_left (mem_sdiff.mp hwT).2⟩

/-- A chosen first ordinary vertex at each end (any vertex where there is none). -/
def firstOrd (H : Labels q.final.card) (J : Finset (Piece n)) (w : Piece n) : Piece n :=
  if h : ∃ i, (q.indexed H).Adj w i ∧ i ∈ usable R.graph J w ∧ i ∈ q.ordinary then h.choose
  else w

theorem firstOrd_spec (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) {w : Piece n}
    (hw : w ∈ q.twoEnds H J) :
    (q.indexed H).Adj w (q.firstOrd H J w) ∧ q.firstOrd H J w ∈ usable R.graph J w ∧
      q.firstOrd H J w ∈ q.ordinary := by
  have h := q.twoEnds_first hj hh hw
  unfold firstOrd
  rw [dite_eq_left h]
  exact h.choose_spec

/-- At least `(2q - j - 2a)₊` ends of two-terminal heavy components are counted at height `t`,
`j` the uncounted terminals of the nontrivial heavy components. -/
theorem twoEnds_count (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : 2 ≤ (q.terminals J).card) (t : ℝ) :
    (((max 0 (2*((q.heavyClasses H J).card:ℤ) - (q.uncountedHeavy J t).card -
        2*q.spare H J)) : ℤ):ℝ) ≤ count (q.twoEnds H J) (q.height J) t := by
  have h2 : ∀ K ∈ q.heavyClasses H J, 2 ≤ (K ∩ q.terminals J).card := fun K hK =>
    selected_exits (mem_filter.mp hj).2.core_biconnected (q.ordinary_kept hj hh)
      (mem_selected.mp hK).1 (q.terminal_sub J) ht (mem_selected.mp hK).2
  have hdisj : ((q.heavyClasses H J : Finset (Finset (Piece n))) :
      Set (Finset (Piece n))).PairwiseDisjoint (fun K => K ∩ q.terminals J) := by
    intro K hK L hL hne
    refine disjoint_left.mpr fun V hV hV' => hne ?_
    rw [component_eq (mem_selected.mp (mem_coe.mp hK)).1 (mem_inter.mp hV).1,
      component_eq (mem_selected.mp (mem_coe.mp hL)).1 (mem_inter.mp hV').1]
  have hc := counted_two_ends (q.heavyClasses H J) (fun K => K ∩ q.terminals J)
    (q.uncounted J t) h2 hdisj
  have hsum := q.class_terminals_sum hj hh
  have hsub1 : ((q.heavyClasses H J).biUnion (fun K => K ∩ q.terminals J)) ∩
      q.uncounted J t ⊆ q.uncountedHeavy J t := by
    intro V hV
    obtain ⟨hV,hu⟩ := mem_inter.mp hV
    obtain ⟨K,hK,hVK⟩ := mem_biUnion.mp hV
    exact mem_sdiff.mpr ⟨hu,q.heavy_terminal_not_isolate hj hh hK (mem_inter.mp hVK).1
      (mem_inter.mp hVK).2⟩
  have hsub2 : (((q.heavyClasses H J).filter (fun K => (K ∩ q.terminals J).card = 2)).biUnion
      (fun K => K ∩ q.terminals J)) \ q.uncounted J t ⊆
      (q.twoEnds H J).filter (fun w => t ≤ q.height J w) := by
    intro V hV
    obtain ⟨hV2,hnu⟩ := mem_sdiff.mp hV
    obtain ⟨K,-,hVK⟩ := mem_biUnion.mp hV2
    have hVT : V ∈ q.terminals J := (mem_inter.mp hVK).2
    have hcV : V ∈ q.counted J t := by
      by_contra hcV
      exact hnu (mem_sdiff.mpr ⟨hVT,hcV⟩)
    obtain ⟨hm,hle⟩ := mem_filter.mp hcV
    refine mem_filter.mpr ⟨?_,hle⟩
    unfold twoEnds
    exact mem_sdiff.mpr ⟨hV2,fun h => (mem_sdiff.mp h).2 hm⟩
  have hle1 : ((((q.heavyClasses H J).biUnion (fun K => K ∩ q.terminals J)) ∩
      q.uncounted J t).card:ℤ) ≤ (q.uncountedHeavy J t).card := by
    exact_mod_cast card_le_card hsub1
  have hle2 : (((((q.heavyClasses H J).filter (fun K => (K ∩ q.terminals J).card = 2)).biUnion
      (fun K => K ∩ q.terminals J)) \ q.uncounted J t).card:ℤ) ≤
      ((q.twoEnds H J).filter (fun w => t ≤ q.height J w)).card := by
    exact_mod_cast card_le_card hsub2
  rw [hsum] at hc
  have hm : max 0 (2*((q.heavyClasses H J).card:ℤ) - (q.uncountedHeavy J t).card -
      2*q.spare H J) ≤ ((q.twoEnds H J).filter (fun w => t ≤ q.height J w)).card :=
    max_le (by positivity) (by linarith)
  unfold count
  exact_mod_cast hm

/-- The need at height `t` with the end deduction moved to the counted two-terminal ends: for
`0 ≤ ω ≤ 0.065` each counted end costs `ω` and the fee keeps `(0.065 - ω)(2q - j₀ - 2a)₊`. -/
theorem markNeed_le_ends (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hk : 1 ≤ (q.heavyClasses H J).card) (ht : 3 ≤ (q.terminals J).card) (b : Bool) (t : ℝ)
    {ω : ℝ} (hω0 : 0 ≤ ω) (hω : ω ≤ 0.065) :
    q.markNeed H J b t ≤ Paths.Rank.blockNeedW (q.isolates J).card (q.heavyClasses H J).card
        ((q.terminals J \ q.marked J).card) (((q.terminals J \ q.marked J) \ q.isolates J).card)
        (q.spare H J) b ω + ω*count (q.twoEnds H J) (q.height J) t := by
  have h1 := q.markNeed_le_count hj hh hk ht b t
  rw [Paths.Rank.blockNeedU_shift _ _ _ _ (((q.terminals J \ q.marked J) \ q.isolates J).card)]
    at h1
  have hc := q.twoEnds_count hj hh (by omega) t
  have hjm : (((q.terminals J \ q.marked J) \ q.isolates J).card:ℤ) ≤
      (q.uncountedHeavy J t).card := by
    exact_mod_cast q.unmarked_heavy_le J t
  have hcnt : 0 ≤ count (q.twoEnds H J) (q.height J) t := by unfold count; positivity
  have hpos := mul_nonneg hω0 hcnt
  unfold Paths.Rank.blockNeedW
  split_ifs at h1 ⊢ with hk1
  · linarith
  · have hZ : max 0 (2*((q.heavyClasses H J).card:ℤ) - (q.uncountedHeavy J t).card -
        2*q.spare H J) ≤ max 0 (2*((q.heavyClasses H J).card:ℤ) -
        (((q.terminals J \ q.marked J) \ q.isolates J).card:ℤ) - 2*q.spare H J) :=
      max_le_max le_rfl (by linarith)
    have hMM : (((max 0 (2*((q.heavyClasses H J).card:ℤ) - (q.uncountedHeavy J t).card -
        2*q.spare H J)) : ℤ):ℝ) ≤ (((max 0 (2*((q.heavyClasses H J).card:ℤ) -
        (((q.terminals J \ q.marked J) \ q.isolates J).card:ℤ) - 2*q.spare H J)) : ℤ):ℝ) := by
      exact_mod_cast hZ
    have k1 := mul_le_mul_of_nonneg_left hMM (show (0:ℝ) ≤ 0.065 - ω by linarith)
    have k2 := mul_le_mul_of_nonneg_left hc hω0
    nlinarith

namespace Orientation
variable {q} (o : q.Orientation H J) (a : q.Assignments J S)

include o a in
/-- `marks_blockU` with the end deduction at the counted heights: the fee is `blockNeedW ω`
and the ends add `ω Σ_{w ∈ twoEnds} ū_w`. -/
theorem marks_blockW (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hh : Forest H (q.heavyPool J))
    (hT : Covers T (q.blockEdges J) H q.cap)
    (g : Paths.Graphic.Setting (q.blockEdges J) H S (q.directEdges H J))
    (debt : Vec q.final.card) (hs : ∀ e ∈ S, debt e ≤ q.cap e)
    (hc : ∀ e ∈ S, debt e ≤ Paths.Price.cap)
    (hk : 1 ≤ (q.heavyClasses H J).card) (ht : 3 ≤ (q.terminals J).card) (b : Bool)
    (size : ∀ t : ℝ, b = true → 8 ≤ (q.terminals J).card + (q.uncounted J t).card)
    (bridge : ∀ t : ℝ, (q.uncounted J t).card = 1 → (q.uncountedHeavy J t).card = 0 →
      (q.terminals J).card ≤ 5 →
      ¬(q.spare H J = 2 ∧ (q.countedIsolates J t).card = 0 ∧ (q.heavyClasses H J).card = 1) →
      1 ≤ (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card)
    {ω : ℝ} (hω0 : 0 ≤ ω) (hω : ω ≤ 0.065) :
    1.25*(∑ U ∈ q.marked J, q.height J U)+(∑ e ∈ S, debt e) ≤
      (∑ e ∈ T \ H, q.cap e) + q.directBudget J +
      (Column.ell:ℝ)*Paths.Rank.blockNeedW (q.isolates J).card (q.heavyClasses H J).card
        ((q.terminals J \ q.marked J).card) (((q.terminals J \ q.marked J) \ q.isolates J).card)
        (q.spare H J) b ω + ω*(∑ w ∈ q.twoEnds H J, q.height J w) :=
  o.integrated_ends hx hq hj hT g debt hs hc _ ω (q.twoEnds H J) fun t _ _ => by
    have h := o.mark_height a hj hh hk (by omega) b size bridge t
    have hf := q.markNeed_le_ends hj hh hk ht b t hω0 hω
    dsimp only [Orientation.edges] at h
    linarith

include o a in
/-- `block_budgetU` with the fee `blockNeedW ω` and the end term `ω Σ_{w ∈ twoEnds} ū_w`. -/
theorem block_budgetW (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hh : Forest H (q.heavyPool J))
    (hT : Covers T (q.blockEdges J) H q.cap)
    (g : Paths.Graphic.Setting (q.blockEdges J) H S (q.directEdges H J))
    (debt : Vec q.final.card) (hs : ∀ e ∈ S, debt e ≤ q.cap e)
    (hc : ∀ e ∈ S, debt e ≤ Paths.Price.cap)
    (hk : 1 ≤ (q.heavyClasses H J).card) (ht : 3 ≤ (q.terminals J).card) (b : Bool)
    (size : ∀ t : ℝ, b = true → 8 ≤ (q.terminals J).card + (q.uncounted J t).card)
    (bridge : ∀ t : ℝ, (q.uncounted J t).card = 1 → (q.uncountedHeavy J t).card = 0 →
      (q.terminals J).card ≤ 5 →
      ¬(q.spare H J = 2 ∧ (q.countedIsolates J t).card = 0 ∧ (q.heavyClasses H J).card = 1) →
      1 ≤ (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card)
    {ω : ℝ} (hω0 : 0 ≤ ω) (hω : ω ≤ 0.065) :
    (((T \ H).card:ℝ) - ∑ e ∈ T \ H, q.cap e) +
      (1.25*(∑ U ∈ q.marked J, q.height J U) + ∑ e ∈ S, debt e) +
      (2*(Paths.Price.L:ℝ)*(q.spare H J:ℝ) + 4*(Paths.Price.L:ℝ)*(((q.heavyClasses H J).card:ℝ)-1) +
        ((Paths.Price.L:ℝ)-Paths.Price.eps)*((q.isolates J).card:ℝ) +
        ((Paths.Price.stopRate (q.isolates J).card:ℝ)*Paths.Price.eps +
          (((if b then Paths.Price.cs else 0 : ℚ)):ℝ))*(((q.heavyClasses H J).card:ℝ)-1) +
        (Paths.Price.ae:ℝ)*(q.spare H J:ℝ)) ≤
    (Column.R:ℝ)*((q.terminals J).card - 2) + q.directBudget J +
      (Column.ell:ℝ)*(Paths.Rank.blockNeedW (q.isolates J).card (q.heavyClasses H J).card
          ((q.terminals J \ q.marked J).card) (((q.terminals J \ q.marked J) \ q.isolates J).card)
          (q.spare H J) b ω -
        (2.004*(q.spare H J:ℝ) + (2 - (Paths.Rank.price (q.isolates J).card b:ℝ)/1000)*
          (((q.heavyClasses H J).card:ℝ)-1))) +
      ω*(∑ w ∈ q.twoEnds H J, q.height J w) := by
  have h1 := o.marks_blockW a hx hq hj hh hT g debt hs hc hk ht b size bridge hω0 hω
  have h2 := hT.rank_eq ((q.block_sub J).trans q.F_sub)
  have h3 := q.block_rank hj hh
  have hsur := (Rat.cast_le (K := ℝ)).mpr (Paths.Price.block_surplus
    ((q.isolates J).card:ℤ) ((q.heavyClasses H J).card:ℤ) (q.spare H J) b (by exact_mod_cast hk))
  have hT' : ((q.terminals J).card:ℝ) =
      ((q.isolates J).card:ℝ) + 2*((q.heavyClasses H J).card:ℝ) + (q.spare H J:ℝ) := by
    have : ((q.terminals J).card:ℤ) =
        ((q.isolates J).card:ℤ) + 2*((q.heavyClasses H J).card:ℤ) + q.spare H J := by
      unfold spare; ring
    exact_mod_cast this
  push_cast at hsur
  rw [hT']
  linarith

include o a in
/-- `block_budget_stopsU1` with the fee `blockNeedW ω` and the end term
`ω Σ_{w ∈ twoEnds} ū_w`. -/
theorem block_budget_stopsW (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hh : Forest H (q.heavyPool J))
    (hT : Covers T (q.blockEdges J) H q.cap)
    (g : Paths.Graphic.Setting (q.blockEdges J) H S (q.directEdges H J))
    (debt : Vec q.final.card) (hs : ∀ e ∈ S, debt e ≤ q.cap e)
    (hc : ∀ e ∈ S, debt e ≤ Paths.Price.cap)
    (hk : 1 ≤ (q.heavyClasses H J).card) (ht : 3 ≤ (q.terminals J).card) (b : Bool)
    (size : ∀ t : ℝ, b = true → 8 ≤ (q.terminals J).card + (q.uncounted J t).card)
    (bridge : ∀ t : ℝ, (q.uncounted J t).card = 1 → (q.uncountedHeavy J t).card = 0 →
      (q.terminals J).card ≤ 5 →
      ¬(q.spare H J = 2 ∧ (q.countedIsolates J t).card = 0 ∧ (q.heavyClasses H J).card = 1) →
      1 ≤ (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card)
    (s : ℤ) (hs0 : 0 ≤ s) (hsp : s ≤ (q.isolates J).card)
    (hsi : s ≤ Paths.Price.stopNum (q.isolates J).card*(((q.heavyClasses H J).card:ℤ)-1))
    (hspecial : (q.terminals J \ q.marked J).card = 0 → q.spare H J = 0 →
      ((q.isolates J).card:ℤ) = 2 → ((q.heavyClasses H J).card:ℤ) = 2 → s ≤ 1)
    {ω : ℝ} (hω0 : 0 ≤ ω) (hω : ω ≤ 0.065) :
    (((T \ H).card:ℝ) - ∑ e ∈ T \ H, q.cap e) +
      (1.25*(∑ U ∈ q.marked J, q.height J U) + ∑ e ∈ S, debt e) +
      (2*(Paths.Price.L:ℝ)*(q.spare H J:ℝ) + 4*(Paths.Price.L:ℝ)*(((q.heavyClasses H J).card:ℝ)-1) +
        ((Paths.Price.L:ℝ)-Paths.Price.eps)*((q.isolates J).card:ℝ) +
        (Paths.Price.eps:ℝ)*s +
        (((if b then Paths.Price.cs else 0 : ℚ)):ℝ)*(((q.heavyClasses H J).card:ℝ)-1) +
        (Paths.Price.ae:ℝ)*(q.spare H J:ℝ)) ≤
    (Column.R:ℝ)*((q.terminals J).card - 2) + q.directBudget J +
      (Column.ell:ℝ)*(Paths.Rank.blockNeedW (q.isolates J).card (q.heavyClasses H J).card
          ((q.terminals J \ q.marked J).card) (((q.terminals J \ q.marked J) \ q.isolates J).card)
          (q.spare H J) b ω -
        (2.004*(q.spare H J:ℝ) + (2 - (Paths.Rank.price (q.isolates J).card b:ℝ)/1000)*
          (((q.heavyClasses H J).card:ℝ)-1)) -
        0.152*(Paths.Rank.stops (q.isolates J).card (q.heavyClasses H J).card
          ((q.terminals J \ q.marked J).card) (q.spare H J):ℝ)) +
      ω*(∑ w ∈ q.twoEnds H J, q.height J w) := by
  have h := o.block_budgetW a hx hq hj hh hT g debt hs hc hk ht b size bridge hω0 hω
  have hr := (Rat.cast_le (K := ℝ)).mpr (Paths.Price.stop_reserve_one ((q.isolates J).card:ℤ)
    ((q.heavyClasses H J).card:ℤ) ((q.terminals J \ q.marked J).card) (q.spare H J) s
    (by exact_mod_cast hk) hs0 hsp hsi
    (fun hu ha hp hq' => hspecial (by exact_mod_cast hu) ha hp hq'))
  push_cast at hr h ⊢
  linarith

end Orientation

/-- The integrated end deduction at the two-terminal ends is paid by the end allowances at their
first ordinary vertices: `0.038 Σ ū_w ≤ Σ 0.131(2ℓ_i + e_w)/4`, `0.065 Σ ū_w ≤ Σ 0.056(2ℓ_i + e_w)`. -/
theorem twoEnds_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hh : Forest H (q.heavyPool J)) :
    0.038*(∑ w ∈ q.twoEnds H J, q.height J w) ≤
        ∑ w ∈ q.twoEnds H J, 0.131*(2*q.loss (q.firstOrd H J w) + (cutSum x w - 2))/4 ∧
      0.065*(∑ w ∈ q.twoEnds H J, q.height J w) ≤
        ∑ w ∈ q.twoEnds H J, 0.056*(2*q.loss (q.firstOrd H J w) + (cutSum x w - 2)) := by
  refine q.ends_paid hx hq hj (q.twoEnds H J) (q.firstOrd H J) fun w hw => ?_
  obtain ⟨-,hu,ho⟩ := q.firstOrd_spec hj hh hw
  exact ⟨q.twoEnds_marked hw,fun hi => disjoint_left.mp hi hu ho,hu,ho⟩

namespace Orientation
variable {q} (o : q.Orientation H J) (a : q.Assignments J S)

include o a in
/-- The block budget with the higher end deduction `ω = 0.065` paid by the end allowances
`0.056(2ℓ_i + e_w)` (draft line 2621): no end term remains in the fee. -/
theorem block_budget_ends_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hh : Forest H (q.heavyPool J))
    (hT : Covers T (q.blockEdges J) H q.cap)
    (g : Paths.Graphic.Setting (q.blockEdges J) H S (q.directEdges H J))
    (debt : Vec q.final.card) (hs : ∀ e ∈ S, debt e ≤ q.cap e)
    (hc : ∀ e ∈ S, debt e ≤ Paths.Price.cap)
    (hk : 1 ≤ (q.heavyClasses H J).card) (ht : 3 ≤ (q.terminals J).card) (b : Bool)
    (size : ∀ t : ℝ, b = true → 8 ≤ (q.terminals J).card + (q.uncounted J t).card)
    (bridge : ∀ t : ℝ, (q.uncounted J t).card = 1 → (q.uncountedHeavy J t).card = 0 →
      (q.terminals J).card ≤ 5 →
      ¬(q.spare H J = 2 ∧ (q.countedIsolates J t).card = 0 ∧ (q.heavyClasses H J).card = 1) →
      1 ≤ (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card)
    (s : ℤ) (hs0 : 0 ≤ s) (hsp : s ≤ (q.isolates J).card)
    (hsi : s ≤ Paths.Price.stopNum (q.isolates J).card*(((q.heavyClasses H J).card:ℤ)-1))
    (hspecial : (q.terminals J \ q.marked J).card = 0 → q.spare H J = 0 →
      ((q.isolates J).card:ℤ) = 2 → ((q.heavyClasses H J).card:ℤ) = 2 → s ≤ 1) :
    (((T \ H).card:ℝ) - ∑ e ∈ T \ H, q.cap e) +
      (1.25*(∑ U ∈ q.marked J, q.height J U) + ∑ e ∈ S, debt e) +
      (2*(Paths.Price.L:ℝ)*(q.spare H J:ℝ) + 4*(Paths.Price.L:ℝ)*(((q.heavyClasses H J).card:ℝ)-1) +
        ((Paths.Price.L:ℝ)-Paths.Price.eps)*((q.isolates J).card:ℝ) +
        (Paths.Price.eps:ℝ)*s +
        (((if b then Paths.Price.cs else 0 : ℚ)):ℝ)*(((q.heavyClasses H J).card:ℝ)-1) +
        (Paths.Price.ae:ℝ)*(q.spare H J:ℝ)) ≤
    (Column.R:ℝ)*((q.terminals J).card - 2) + q.directBudget J +
      (Column.ell:ℝ)*(Paths.Rank.blockNeedW (q.isolates J).card (q.heavyClasses H J).card
          ((q.terminals J \ q.marked J).card) (((q.terminals J \ q.marked J) \ q.isolates J).card)
          (q.spare H J) b 0.065 -
        (2.004*(q.spare H J:ℝ) + (2 - (Paths.Rank.price (q.isolates J).card b:ℝ)/1000)*
          (((q.heavyClasses H J).card:ℝ)-1)) -
        0.152*(Paths.Rank.stops (q.isolates J).card (q.heavyClasses H J).card
          ((q.terminals J \ q.marked J).card) (q.spare H J):ℝ)) +
      ∑ w ∈ q.twoEnds H J, 0.056*(2*q.loss (q.firstOrd H J w) + (cutSum x w - 2)) := by
  have h := o.block_budget_stopsW a hx hq hj hh hT g debt hs hc hk ht b size bridge s hs0 hsp
    hsi hspecial (ω := 0.065) (by norm_num) le_rfl
  have hp := (q.twoEnds_paid hx hq hj hh).2
  linarith

include o a in
/-- The block budget with the lower end deduction `ω = 0.038` paid by the end allowances
`0.131(2ℓ_i + e_w)/4` (draft line 2621); the fee keeps `0.027 (2q - j₀ - 2a)₊`. -/
theorem block_budget_ends_paid38 (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hh : Forest H (q.heavyPool J))
    (hT : Covers T (q.blockEdges J) H q.cap)
    (g : Paths.Graphic.Setting (q.blockEdges J) H S (q.directEdges H J))
    (debt : Vec q.final.card) (hs : ∀ e ∈ S, debt e ≤ q.cap e)
    (hc : ∀ e ∈ S, debt e ≤ Paths.Price.cap)
    (hk : 1 ≤ (q.heavyClasses H J).card) (ht : 3 ≤ (q.terminals J).card) (b : Bool)
    (size : ∀ t : ℝ, b = true → 8 ≤ (q.terminals J).card + (q.uncounted J t).card)
    (bridge : ∀ t : ℝ, (q.uncounted J t).card = 1 → (q.uncountedHeavy J t).card = 0 →
      (q.terminals J).card ≤ 5 →
      ¬(q.spare H J = 2 ∧ (q.countedIsolates J t).card = 0 ∧ (q.heavyClasses H J).card = 1) →
      1 ≤ (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card)
    (s : ℤ) (hs0 : 0 ≤ s) (hsp : s ≤ (q.isolates J).card)
    (hsi : s ≤ Paths.Price.stopNum (q.isolates J).card*(((q.heavyClasses H J).card:ℤ)-1))
    (hspecial : (q.terminals J \ q.marked J).card = 0 → q.spare H J = 0 →
      ((q.isolates J).card:ℤ) = 2 → ((q.heavyClasses H J).card:ℤ) = 2 → s ≤ 1) :
    (((T \ H).card:ℝ) - ∑ e ∈ T \ H, q.cap e) +
      (1.25*(∑ U ∈ q.marked J, q.height J U) + ∑ e ∈ S, debt e) +
      (2*(Paths.Price.L:ℝ)*(q.spare H J:ℝ) + 4*(Paths.Price.L:ℝ)*(((q.heavyClasses H J).card:ℝ)-1) +
        ((Paths.Price.L:ℝ)-Paths.Price.eps)*((q.isolates J).card:ℝ) +
        (Paths.Price.eps:ℝ)*s +
        (((if b then Paths.Price.cs else 0 : ℚ)):ℝ)*(((q.heavyClasses H J).card:ℝ)-1) +
        (Paths.Price.ae:ℝ)*(q.spare H J:ℝ)) ≤
    (Column.R:ℝ)*((q.terminals J).card - 2) + q.directBudget J +
      (Column.ell:ℝ)*(Paths.Rank.blockNeedW (q.isolates J).card (q.heavyClasses H J).card
          ((q.terminals J \ q.marked J).card) (((q.terminals J \ q.marked J) \ q.isolates J).card)
          (q.spare H J) b 0.038 -
        (2.004*(q.spare H J:ℝ) + (2 - (Paths.Rank.price (q.isolates J).card b:ℝ)/1000)*
          (((q.heavyClasses H J).card:ℝ)-1)) -
        0.152*(Paths.Rank.stops (q.isolates J).card (q.heavyClasses H J).card
          ((q.terminals J \ q.marked J).card) (q.spare H J):ℝ)) +
      ∑ w ∈ q.twoEnds H J, 0.131*(2*q.loss (q.firstOrd H J w) + (cutSum x w - 2))/4 := by
  have h := o.block_budget_stopsW a hx hq hj hh hT g debt hs hc hk ht b size bridge s hs0 hsp
    hsi hspecial (ω := 0.038) (by norm_num) (by norm_num)
  have hp := (q.twoEnds_paid hx hq hj hh).1
  linarith

end Orientation
end Reservations.Bands.Region.Schedule
