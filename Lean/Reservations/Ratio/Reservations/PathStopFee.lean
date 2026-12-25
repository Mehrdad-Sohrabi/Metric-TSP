import Reservations.PathPendant

/-!
# The block fee with the stop credit at the unmarked-terminal count

`Paths.Rank.blockInt` charges the stop credit `0.152·stops p k 0 a` of the draft's
deduction `𝓑` in every block, including the special unit at `a = 0`, `p = q = 2`. The draft
adds that unit only at `u = 0`, where no owner is possible (all six terminals counted,
hence of degree three). The number of uncounted terminals at any height is at least the
number `u₀` of unmarked terminals, so the credit `stops p k u₀ a` bounds the per-height
credit as well. With it the main-stop reserve needs no stops in the special block only
when every terminal is marked (`block_budget_stopsU`), which is the case the draft treats.
The fee `blockNeedU` is at most `blockNeed` (`blockNeedU_le`).
-/
noncomputable section
namespace Reservations.Paths.Rank

def blockIntU (p k u₀ j₀ a : ℤ) (b : Bool) : ℤ :=
  2004*a + (2000 - price p b)*(k-1) + 65*max 0 (2*k-j₀-2*a) + 152*stops p k u₀ a +
    (if b = false ∧ p = 0 ∧ k = 2 ∧ a = 0 then 1212 else 0) +
    (if b = true ∧ p = 1 ∧ k = 3 ∧ a = 0 then 436 else 0) +
    (if b = true ∧ a = 0 ∧ k ≤ 3 then 369*(k-1) else 0)

theorem low_le_blockU (m a j u k u₀ j₀ : ℤ) (b : Bool) (hk : 2 ≤ k)
    (h0 : 0 ≤ u₀) (hu₀ : u₀ ≤ u) (hj₀ : j₀ ≤ j) :
    2004*a + (2000-price (m+u-j) b)*(k-1) + 38*(2*k-j-2*a) +
        152*stops (m+u-j) k u a +
        (if b = false ∧ u = 0 ∧ k = 2 ∧ m = 0 ∧ a = 0 ∧ j = 0 then 1212 else 0) +
        (if b = true ∧ u = 1 ∧ k = 3 ∧ m = 0 ∧ a = 0 ∧ j = 0 then 436 else 0) ≤
      blockIntU (m+u-j) k u₀ j₀ a b := by
  unfold blockIntU
  have h1 := Paths.Price.stops_le_of_le (m+u-j) k u₀ u a h0 hu₀
  have h2 : 38*(2*k-j-2*a) ≤ 65*max 0 (2*k-j₀-2*a) := by
    have := le_max_left 0 (2*k-j₀-2*a)
    have := le_max_right 0 (2*k-j₀-2*a)
    omega
  have e3 : (0:ℤ) ≤ (if b = true ∧ a = 0 ∧ k ≤ 3 then 369*(k-1) else 0) := by
    split_ifs <;> omega
  have e1 : (if b = false ∧ u = 0 ∧ k = 2 ∧ m = 0 ∧ a = 0 ∧ j = 0 then (1212:ℤ) else 0) ≤
      (if b = false ∧ m+u-j = 0 ∧ k = 2 ∧ a = 0 then 1212 else 0) := by
    by_cases h : b = false ∧ u = 0 ∧ k = 2 ∧ m = 0 ∧ a = 0 ∧ j = 0
    · rw [ite_eq_left h,ite_eq_left ⟨h.1,by omega,h.2.2.1,h.2.2.2.2.1⟩]
    · rw [ite_eq_right h]
      split_ifs <;> omega
  have e2 : (if b = true ∧ u = 1 ∧ k = 3 ∧ m = 0 ∧ a = 0 ∧ j = 0 then (436:ℤ) else 0) ≤
      (if b = true ∧ m+u-j = 1 ∧ k = 3 ∧ a = 0 then 436 else 0) := by
    by_cases h : b = true ∧ u = 1 ∧ k = 3 ∧ m = 0 ∧ a = 0 ∧ j = 0
    · rw [ite_eq_left h,ite_eq_left ⟨h.1,by omega,h.2.2.1,h.2.2.2.2.1⟩]
    · rw [ite_eq_right h]
      split_ifs <;> omega
  linarith

theorem high_le_blockU (m a j u k u₀ j₀ : ℤ) (b : Bool) (hj : 0 ≤ j) (hk : 2 ≤ k)
    (hj₀ : j₀ ≤ j) :
    2004*a + (if k = 1 then 0 else 621*(k-1)+65*(2*k-j-2*a)) +
        (if m = 0 ∧ a = 0 ∧ k = 1 ∧ j = 0 then 4 else 0) +
        (if m = 0 ∧ a = 0 ∧ 2 ≤ k ∧ k+j = 3 then 369*(k-1) else 0) ≤
      blockIntU (m+u-j) k u₀ j₀ a b := by
  unfold blockIntU
  rw [ite_eq_right (show k ≠ 1 by omega),ite_eq_right (show ¬(m = 0 ∧ a = 0 ∧ k = 1 ∧ j = 0) by omega)]
  have hs := stops_nn (m+u-j) k u₀ a
  have hp := price_le (m+u-j) b
  have hpu := price_unaffected (m+u-j)
  have h2 : 65*(2*k-j-2*a) ≤ 65*max 0 (2*k-j₀-2*a) := by
    have := le_max_right 0 (2*k-j₀-2*a)
    omega
  have e1 : (0:ℤ) ≤ (if b = false ∧ m+u-j = 0 ∧ k = 2 ∧ a = 0 then 1212 else 0) := by
    split_ifs <;> omega
  have e2 : (0:ℤ) ≤ (if b = true ∧ m+u-j = 1 ∧ k = 3 ∧ a = 0 then 436 else 0) := by
    split_ifs <;> omega
  have hk1 : (0:ℤ) ≤ k-1 := by omega
  have e3 : (0:ℤ) ≤ (if b = true ∧ a = 0 ∧ k ≤ 3 then 369*(k-1) else 0) := by
    split_ifs <;> omega
  have key : (if m = 0 ∧ a = 0 ∧ 2 ≤ k ∧ k+j = 3 then 369*(k-1) else 0) + 621*(k-1) ≤
      (2000 - price (m+u-j) b)*(k-1) + (if b = true ∧ a = 0 ∧ k ≤ 3 then 369*(k-1) else 0) := by
    by_cases hc : m = 0 ∧ a = 0 ∧ 2 ≤ k ∧ k+j = 3
    · rw [ite_eq_left hc]
      cases b
      · have h990 := mul_le_mul_of_nonneg_right
          (show (990:ℤ) ≤ 2000 - price (m+u-j) false by omega) hk1
        have hz : (if false = true ∧ a = 0 ∧ k ≤ 3 then 369*(k-1) else (0:ℤ)) = 0 :=
          ite_eq_right (by simp)
        rw [hz]
        linarith
      · have h621 := mul_le_mul_of_nonneg_right
          (show (621:ℤ) ≤ 2000 - price (m+u-j) true by have := price_le (m+u-j) true; omega) hk1
        rw [ite_eq_left ⟨rfl,hc.2.1,by omega⟩]
        linarith
    · rw [ite_eq_right hc]
      have h621 := mul_le_mul_of_nonneg_right
        (show (621:ℤ) ≤ 2000 - price (m+u-j) b by omega) hk1
      linarith
  linarith

def blockNeedU (p k u₀ j₀ a : ℤ) (b : Bool) : ℝ :=
  if k = 1 then 2.004*(a:ℝ) + ((oneRow p a : ℤ):ℝ)/100000000 + (if a = 0 ∧ 3 ≤ p then 0.004 else 0)
  else ((blockIntU p k u₀ j₀ a b : ℤ):ℝ)/1000

theorem need_le_blockU (m a j u p k u₀ j₀ : ℤ) (b : Bool) (h0 : 0 ≤ u₀) (hu₀ : u₀ ≤ u)
    (hj₀ : j₀ ≤ j) (hm : 0 ≤ m) (ha : 0 ≤ a) (hj : 0 ≤ j)
    (hju : j ≤ u) (hp : p = m + u - j) (hk : 1 ≤ k) (hsize : k = 1 → 0 < p + a)
    (even : u = 0 → (m+a)%2 = 0) (isolate : 0 < m → k = 1 → 2 ≤ p + a) :
    (if u ≤ 1 then
      (if k = 1 then 2.004*(a:ℝ) + ((max 0 (lossOne m a j u) : ℤ):ℝ)/100000000
      else ((2004*a + (2000-price (m+u-j) b)*(k-1) + 38*(2*k-j-2*a) +
        152*stops (m+u-j) k u a +
        (if b = false ∧ u = 0 ∧ k = 2 ∧ m = 0 ∧ a = 0 ∧ j = 0 then 1212 else 0) +
        (if b = true ∧ u = 1 ∧ k = 3 ∧ m = 0 ∧ a = 0 ∧ j = 0 then 436 else 0) : ℤ):ℝ)/1000)
    else ((2004*a + (if k = 1 then 0 else 621*(k-1)+65*(2*k-j-2*a)) +
        (if m = 0 ∧ a = 0 ∧ k = 1 ∧ j = 0 then 4 else 0) +
        (if m = 0 ∧ a = 0 ∧ 2 ≤ k ∧ k+j = 3 then 369*(k-1) else 0) : ℤ):ℝ)/1000) ≤
    blockNeedU p k u₀ j₀ a b := by
  subst hp
  unfold blockNeedU
  have hrow0 := oneRow_nn (m+u-j) a
  have hrow0R : (0:ℝ) ≤ ((oneRow (m+u-j) a : ℤ):ℝ) := by exact_mod_cast hrow0
  have hite : (0:ℝ) ≤ (if a = 0 ∧ 3 ≤ m+u-j then (0.004:ℝ) else 0) := by
    split_ifs <;> norm_num
  by_cases hu : u ≤ 1
  · rw [ite_eq_left hu]
    by_cases hk1 : k = 1
    · rw [ite_eq_left hk1,ite_eq_left hk1]
      have hrow := lossOne_row hm ha hj hju hu (hsize hk1) even (fun h => isolate h hk1)
      have hrowR : ((max 0 (lossOne m a j u) : ℤ):ℝ) ≤ ((oneRow (m+u-j) a : ℤ):ℝ) := by
        exact_mod_cast hrow
      linarith
    · rw [ite_eq_right hk1,ite_eq_right hk1]
      have h := low_le_blockU m a j u k u₀ j₀ b (by omega) h0 hu₀ hj₀
      have hR := (Int.cast_le (R := ℝ)).mpr h
      linarith
  · rw [ite_eq_right hu]
    by_cases hk1 : k = 1
    · rw [ite_eq_left hk1]
      subst hk1
      by_cases hz : m = 0 ∧ a = 0 ∧ j = 0
      · obtain ⟨rfl,rfl,rfl⟩ := hz
        have hu2 : 2 ≤ u := by omega
        rw [ite_eq_left (rfl : (1:ℤ) = 1),
          ite_eq_left (show (0:ℤ) = 0 ∧ (0:ℤ) = 0 ∧ (1:ℤ) = 1 ∧ (0:ℤ) = 0 from ⟨rfl,rfl,rfl,rfl⟩),
          ite_eq_right (show ¬((0:ℤ) = 0 ∧ (0:ℤ) = 0 ∧ 2 ≤ (1:ℤ) ∧ 1+0 = (3:ℤ)) by omega)]
        rcases (show u = 2 ∨ 3 ≤ u by omega) with rfl|h3
        · have hr : oneRow (0+2-0) 0 = 102799954 := by norm_num [oneRow]
          rw [hr,ite_eq_right (show ¬((0:ℤ) = 0 ∧ 3 ≤ (0:ℤ)+2-0) by omega)]
          push_cast
          norm_num
        · rw [ite_eq_left (show (0:ℤ) = 0 ∧ 3 ≤ 0+u-0 by omega)]
          push_cast
          linarith
      · rw [ite_eq_right (show ¬(m = 0 ∧ a = 0 ∧ (1:ℤ) = 1 ∧ j = 0) by tauto),
          ite_eq_right (show ¬(m = 0 ∧ a = 0 ∧ 2 ≤ (1:ℤ) ∧ 1+j = 3) by omega),
          ite_eq_left rfl]
        push_cast
        linarith
    · rw [ite_eq_right hk1,ite_eq_right hk1]
      have h := high_le_blockU m a j u k u₀ j₀ b hj (by omega) hj₀
      rw [ite_eq_right hk1] at h
      have hR := (Int.cast_le (R := ℝ)).mpr h
      linarith

theorem blockIntU_le (p k u₀ j₀ a : ℤ) (b : Bool) (h0 : 0 ≤ u₀) (hj₀ : 0 ≤ j₀) :
    blockIntU p k u₀ j₀ a b ≤ blockInt p k a b := by
  unfold blockIntU blockInt
  have := Paths.Price.stops_le_of_le p k 0 u₀ a le_rfl h0
  have h1 := le_max_left 0 (2*k-j₀-2*a)
  have h2 := le_max_right 0 (2*k-j₀-2*a)
  have h3 := le_max_left 0 (2*k-2*a)
  have h4 := le_max_right 0 (2*k-2*a)
  have h5 : max 0 (2*k-j₀-2*a) ≤ max 0 (2*k-2*a) := max_le_max le_rfl (by omega)
  omega

theorem blockNeedU_le (p k u₀ j₀ a : ℤ) (b : Bool) (h0 : 0 ≤ u₀) (hj₀ : 0 ≤ j₀) :
    blockNeedU p k u₀ j₀ a b ≤ blockNeed p k a b := by
  unfold blockNeedU blockNeed
  by_cases hk : k = 1
  · rw [ite_eq_left hk,ite_eq_left hk]
  · rw [ite_eq_right hk,ite_eq_right hk]
    have h1 := blockIntU_le p k u₀ j₀ a b h0 hj₀
    have hR : ((blockIntU p k u₀ j₀ a b : ℤ):ℝ) ≤ ((blockInt p k a b : ℤ):ℝ) := by exact_mod_cast h1
    have h1000 : (0:ℝ) < 1000 := by norm_num
    exact div_le_div_of_nonneg_right hR h1000.le

end Reservations.Paths.Rank

namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H S T : Labels q.final.card} {J : Finset (Piece n)}

/-- The unmarked terminals are uncounted at every height. -/
theorem unmarked_le (J : Finset (Piece n)) (t : ℝ) :
    (q.terminals J \ q.marked J).card ≤ (q.uncounted J t).card := by
  refine card_le_card fun U hU => ?_
  obtain ⟨hT,hm⟩ := mem_sdiff.mp hU
  exact mem_sdiff.mpr ⟨hT,fun hc => hm (mem_filter.mp hc).1⟩

/-- A terminal of a heavy class is not an isolate. -/
theorem heavy_terminal_not_isolate (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    {K : Finset (Piece n)} (hK : K ∈ q.heavyClasses H J) {V : Piece n} (hV : V ∈ K)
    (hVt : V ∈ q.terminals J) : V ∉ q.isolates J := by
  intro hi
  have hu : V ∈ unabsorbed (q.indexed H) J (q.terminals J) := by
    rw [q.unabsorbed_eq hj hh Subset.rfl]
    exact mem_inter.mpr ⟨hi,hVt⟩
  obtain ⟨hKc,w,hw⟩ := mem_selected.mp hK
  have hsub := (mem_filter.mp hu).2
  rw [← component_eq hKc hV] at hsub
  exact (mem_sdiff.mp hw).2 (hsub (mem_sdiff.mp hw).1)

/-- The terminals of the heavy classes number `2q + a`. -/
theorem class_terminals_sum (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) :
    (∑ K ∈ q.heavyClasses H J, (((K ∩ q.terminals J).card:ℤ) - 2)) = q.spare H J := by
  have h := selected_terms (q.indexed H) (q.terminal_sub J)
  rw [q.unabsorbed_eq hj hh Subset.rfl,inter_eq_left.mpr
    (show q.isolates J ⊆ q.terminals J from filter_subset _ _)] at h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,spare]
  have hZ : (∑ K ∈ q.heavyClasses H J, ((K ∩ q.terminals J).card:ℤ)) + (q.isolates J).card =
      (q.terminals J).card := by
    rw [← Nat.cast_sum]
    exact_mod_cast h
  unfold heavyClasses at hZ ⊢
  linarith

/-- The marked terminals of the heavy classes with exactly two terminals: the counted ends
of the draft's `ω₂` deduction. -/
def twoEnds (H : Labels q.final.card) (J : Finset (Piece n)) : Finset (Piece n) :=
  (((q.heavyClasses H J).filter (fun K => (K ∩ q.terminals J).card = 2)).biUnion
    (fun K => K ∩ q.terminals J)) \ (q.terminals J \ q.marked J)

/-- There are at least `2q - 2a - j₀` such ends, `j₀` the unmarked heavy terminals. -/
theorem twoEnds_card (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : 2 ≤ (q.terminals J).card) :
    2*((q.heavyClasses H J).card:ℤ) - 2*q.spare H J -
        ((q.terminals J \ q.marked J) \ q.isolates J).card ≤ (q.twoEnds H J).card := by
  have h2 : ∀ K ∈ q.heavyClasses H J, 2 ≤ (K ∩ q.terminals J).card := fun K hK =>
    selected_exits (mem_filter.mp hj).2.core_biconnected (q.ordinary_kept hj hh)
      (mem_selected.mp hK).1 (q.terminal_sub J) ht (mem_selected.mp hK).2
  have hdisj : ((q.heavyClasses H J : Finset (Finset (Piece n))) : Set (Finset (Piece n))).PairwiseDisjoint
      (fun K => K ∩ q.terminals J) := by
    intro K hK L hL hne
    refine disjoint_left.mpr fun V hV hV' => hne ?_
    rw [component_eq (mem_selected.mp (mem_coe.mp hK)).1 (mem_inter.mp hV).1,
      component_eq (mem_selected.mp (mem_coe.mp hL)).1 (mem_inter.mp hV').1]
  have hc := counted_two_ends (q.heavyClasses H J) (fun K => K ∩ q.terminals J)
    (q.terminals J \ q.marked J) h2 hdisj
  have hsum := q.class_terminals_sum hj hh
  have hsub : ((q.heavyClasses H J).biUnion (fun K => K ∩ q.terminals J)) ∩
      (q.terminals J \ q.marked J) ⊆ (q.terminals J \ q.marked J) \ q.isolates J := by
    intro V hV
    obtain ⟨hV,hu⟩ := mem_inter.mp hV
    obtain ⟨K,hK,hVK⟩ := mem_biUnion.mp hV
    exact mem_sdiff.mpr ⟨hu,q.heavy_terminal_not_isolate hj hh hK (mem_inter.mp hVK).1
      (mem_inter.mp hVK).2⟩
  have hle : ((((q.heavyClasses H J).biUnion (fun K => K ∩ q.terminals J)) ∩
      (q.terminals J \ q.marked J)).card:ℤ) ≤ ((q.terminals J \ q.marked J) \ q.isolates J).card := by
    exact_mod_cast card_le_card hsub
  unfold twoEnds
  rw [hsum] at hc
  linarith

/-- The `ω₂` deduction of the refined fee, `ω·ℓ·(2q - j₀ - 2a)₊`, is paid by allowances of at
least `ω·ℓ` at each counted end of a two-terminal heavy class. -/
theorem end_allowance (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : 2 ≤ (q.terminals J).card) (ω : ℝ) (hω : 0 ≤ ω) (A : Piece n → ℝ)
    (hA : ∀ w ∈ q.twoEnds H J, ω*Column.ell ≤ A w) :
    ω*(Column.ell:ℝ)*(max 0 (2*((q.heavyClasses H J).card:ℤ) -
        ((q.terminals J \ q.marked J) \ q.isolates J).card - 2*q.spare H J) : ℤ) ≤
      ∑ w ∈ q.twoEnds H J, A w := by
  have hc := q.twoEnds_card hj hh ht
  have hl : (0:ℝ) ≤ ω*(Column.ell:ℝ) := mul_nonneg hω (by norm_num [Column.ell])
  have hsum : ((q.twoEnds H J).card:ℝ)*(ω*(Column.ell:ℝ)) ≤ ∑ w ∈ q.twoEnds H J, A w := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum hA
  have hm : (max 0 (2*((q.heavyClasses H J).card:ℤ) -
      ((q.terminals J \ q.marked J) \ q.isolates J).card - 2*q.spare H J) : ℤ) ≤
      (q.twoEnds H J).card := max_le (by positivity) (by linarith)
  have hmR : ((max 0 (2*((q.heavyClasses H J).card:ℤ) -
      ((q.terminals J \ q.marked J) \ q.isolates J).card - 2*q.spare H J) : ℤ):ℝ) ≤
      ((q.twoEnds H J).card:ℝ) := by exact_mod_cast hm
  nlinarith

/-- The unmarked terminals of the heavy classes are uncounted at every height. -/
theorem unmarked_heavy_le (J : Finset (Piece n)) (t : ℝ) :
    ((q.terminals J \ q.marked J) \ q.isolates J).card ≤ (q.uncountedHeavy J t).card := by
  refine card_le_card fun U hU => ?_
  obtain ⟨hU,hi⟩ := mem_sdiff.mp hU
  obtain ⟨hT,hm⟩ := mem_sdiff.mp hU
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hT,fun hc => hm (mem_filter.mp hc).1⟩,hi⟩

theorem markNeed_leU (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hk : 1 ≤ (q.heavyClasses H J).card) (ht : 3 ≤ (q.terminals J).card) (b : Bool) (t : ℝ) :
    q.markNeed H J b t ≤ Paths.Rank.blockNeedU (q.isolates J).card (q.heavyClasses H J).card
      ((q.terminals J \ q.marked J).card) (((q.terminals J \ q.marked J) \ q.isolates J).card)
      (q.spare H J) b := by
  have hum := q.unmarked_le J t
  have hjm := q.unmarked_heavy_le J t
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
    (by exact_mod_cast hjm) (by positivity) ha (by positivity)
    (by exact_mod_cast hjle) (by omega) (by exact_mod_cast hk) (fun _ => by omega) par
    (fun h _ => by have := iso h; omega)

namespace Orientation
variable {q} (o : q.Orientation H J) (a : q.Assignments J S)

include o a in
/-- The marks and star debts of an active block with at least three terminals are paid by
the covering tree, the direct budget and `ℓ` times the need of the block. -/
theorem marks_blockU (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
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
      1 ≤ (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card) :
    1.25*(∑ U ∈ q.marked J, q.height J U)+(∑ e ∈ S, debt e) ≤
      (∑ e ∈ T \ H, q.cap e) + q.directBudget J +
      (Column.ell:ℝ)*Paths.Rank.blockNeedU (q.isolates J).card (q.heavyClasses H J).card
        ((q.terminals J \ q.marked J).card) (((q.terminals J \ q.marked J) \ q.isolates J).card)
        (q.spare H J) b :=
  o.marks_integrated a hx hq hj hh hT g debt hs hc hk (by omega) b size bridge _
    (fun t _ _ => q.markNeed_leU hj hh hk ht b t)

include o a in
/-- The block budget pays the covering-forest deficit `Y_J - C_max(J)` of an active block
after the mark credit, together with the pendant reserves `2La`, `4L(q-1)`, `(L-ε)p`,
the main stops and the affected charge, and leaves `A_E` per spare terminal. What remains
is the direct budget and `ℓ` times the part of the block need beyond the deductions
`2.004a+(2-λ_q)(q-1)`: the end deductions, further stops and the table shortfalls. -/
theorem block_budgetU (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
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
      1 ≤ (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card) :
    (((T \ H).card:ℝ) - ∑ e ∈ T \ H, q.cap e) +
      (1.25*(∑ U ∈ q.marked J, q.height J U) + ∑ e ∈ S, debt e) +
      (2*(Paths.Price.L:ℝ)*(q.spare H J:ℝ) + 4*(Paths.Price.L:ℝ)*(((q.heavyClasses H J).card:ℝ)-1) +
        ((Paths.Price.L:ℝ)-Paths.Price.eps)*((q.isolates J).card:ℝ) +
        ((Paths.Price.stopRate (q.isolates J).card:ℝ)*Paths.Price.eps +
          (((if b then Paths.Price.cs else 0 : ℚ)):ℝ))*(((q.heavyClasses H J).card:ℝ)-1) +
        (Paths.Price.ae:ℝ)*(q.spare H J:ℝ)) ≤
    (Column.R:ℝ)*((q.terminals J).card - 2) + q.directBudget J +
      (Column.ell:ℝ)*(Paths.Rank.blockNeedU (q.isolates J).card (q.heavyClasses H J).card
          ((q.terminals J \ q.marked J).card) (((q.terminals J \ q.marked J) \ q.isolates J).card)
          (q.spare H J) b -
        (2.004*(q.spare H J:ℝ) + (2 - (Paths.Rank.price (q.isolates J).card b:ℝ)/1000)*
          (((q.heavyClasses H J).card:ℝ)-1))) := by
  have h1 := o.marks_blockU a hx hq hj hh hT g debt hs hc hk ht b size bridge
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
/-- `block_budget` with the actual main stops `s` in place of the reserve: the reserve
also pays the stop credit `0.152ℓ·stops` of the mark deductions. What remains of the
block need is the end deduction and the table shortfalls. -/
theorem block_budget_stopsU (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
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
      ((q.isolates J).card:ℤ) = 2 → ((q.heavyClasses H J).card:ℤ) = 2 → s = 0) :
    (((T \ H).card:ℝ) - ∑ e ∈ T \ H, q.cap e) +
      (1.25*(∑ U ∈ q.marked J, q.height J U) + ∑ e ∈ S, debt e) +
      (2*(Paths.Price.L:ℝ)*(q.spare H J:ℝ) + 4*(Paths.Price.L:ℝ)*(((q.heavyClasses H J).card:ℝ)-1) +
        ((Paths.Price.L:ℝ)-Paths.Price.eps)*((q.isolates J).card:ℝ) +
        (Paths.Price.eps:ℝ)*s +
        (((if b then Paths.Price.cs else 0 : ℚ)):ℝ)*(((q.heavyClasses H J).card:ℝ)-1) +
        (Paths.Price.ae:ℝ)*(q.spare H J:ℝ)) ≤
    (Column.R:ℝ)*((q.terminals J).card - 2) + q.directBudget J +
      (Column.ell:ℝ)*(Paths.Rank.blockNeedU (q.isolates J).card (q.heavyClasses H J).card
          ((q.terminals J \ q.marked J).card) (((q.terminals J \ q.marked J) \ q.isolates J).card)
          (q.spare H J) b -
        (2.004*(q.spare H J:ℝ) + (2 - (Paths.Rank.price (q.isolates J).card b:ℝ)/1000)*
          (((q.heavyClasses H J).card:ℝ)-1)) -
        0.152*(Paths.Rank.stops (q.isolates J).card (q.heavyClasses H J).card
          ((q.terminals J \ q.marked J).card) (q.spare H J):ℝ)) := by
  have h := o.block_budgetU a hx hq hj hh hT g debt hs hc hk ht b size bridge
  have hr := (Rat.cast_le (K := ℝ)).mpr (Paths.Price.stop_reserve_u ((q.isolates J).card:ℤ)
    ((q.heavyClasses H J).card:ℤ) ((q.terminals J \ q.marked J).card) (q.spare H J) s (by exact_mod_cast hk) hs0 hsp hsi
    (fun hu ha hp hq' => hspecial (by exact_mod_cast hu) ha hp hq'))
  push_cast at hr h ⊢
  linarith

end Orientation
end Reservations.Bands.Region.Schedule
