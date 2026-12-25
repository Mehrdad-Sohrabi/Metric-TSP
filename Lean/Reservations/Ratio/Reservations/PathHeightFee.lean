import Reservations.PathOneExit
import Reservations.SmallImageCore
import Reservations.PathBlockCover

/-!
# The amount the marks need at each height, and its integral

For an active cyclic block (at least one nontrivial heavy class and at least two
terminals) the three cases of the draft (§"Direct edges and marks": at most one
uncounted terminal with one or with several heavy classes, and at least two uncounted
terminals) give, at every height, the price of the counted marks from the two direct
ranks up to an explicit amount `markNeed`. The case of two or more uncounted terminals
now uses the unconditional small-image exclusion. The bridge exclusion and the
terminal bound in affected blocks enter as hypotheses in the form of
`Orientation.single_class` and `Orientation.several_classes`. Any constant `fee` above
`markNeed` at all heights discharges the per-height hypothesis of
`Orientation.integrated`, which then pays the marks and star debts of the block.
-/
noncomputable section
namespace Reservations.Paths.Rank

/-- The positive loss of one heavy class with at most one uncounted terminal, by block
(the rows of the integration table, in hundred-millionths). -/
def oneRow (p a : ℤ) : ℤ :=
  if p = 0 ∧ a = 2 then 99200000 else if p = 0 ∧ a = 1 then 49600000
  else if p = 1 ∧ a = 1 then 100999977 else if p = 1 ∧ a = 2 then 16000000
  else if p = 1 ∧ a = 0 then 51399977 else if p = 2 ∧ a = 0 then 102799954 else 0

theorem oneRow_nn (p a : ℤ) : 0 ≤ oneRow p a := by
  unfold oneRow
  split_ifs <;> omega

/-- Within a block the positive part of `lossOne` is at most the row of the block. -/
theorem lossOne_row {m a j u : ℤ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hj : 0 ≤ j) (hju : j ≤ u)
    (hu : u ≤ 1) (hsize : 0 < m+u-j+a) (even : u = 0 → (m+a)%2 = 0)
    (isolate : 0 < m → 2 ≤ m+u-j+a) :
    max 0 (lossOne m a j u) ≤ oneRow (m+u-j) a := by
  rcases le_or_gt (lossOne m a j u) 0 with h|h
  · rw [max_eq_left h]
    exact oneRow_nn _ _
  rw [max_eq_right h.le]
  rcases one_failure hm ha hj hju hu hsize even isolate h with
    ⟨rfl,hma,hv⟩|⟨rfl,rfl,rfl,rfl,hv⟩|⟨rfl,rfl,rfl,rfl,hv⟩|⟨rfl,rfl,rfl,rfl,hv⟩
  · have hj0 : j = 0 := by omega
    subst hj0
    rw [hv]
    have hc : (m = 0 ∧ a = 2) ∨ (m = 1 ∧ a = 1) ∨ (m = 2 ∧ a = 0) := by omega
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [oneRow]
  all_goals rw [hv]; norm_num [oneRow]

theorem stops_nn (p q u a : ℤ) : 0 ≤ stops p q u a := by
  unfold stops
  split_ifs <;> omega

theorem stops_le (p q u a : ℤ) : stops p q u a ≤ stops p q 0 a := by
  unfold stops
  split_ifs <;> omega

theorem price_le (p : ℤ) (b : Bool) : price p b ≤ 1379 := by
  unfold price
  split_ifs <;> omega

theorem price_unaffected (p : ℤ) : price p false ≤ 1010 := by
  unfold price
  split_ifs <;> simp_all

/-- The amount a block with `k ≥ 2` nontrivial heavy classes may need per unit height,
in thousandths: the deductions with the largest `ω₂` and the end deduction, plus the
shortfalls of the table and, in an affected block, the affected-block exception. -/
def blockInt (p k a : ℤ) (b : Bool) : ℤ :=
  2004*a + (2000 - price p b)*(k-1) + 65*max 0 (2*k-2*a) + 152*stops p k 0 a +
    (if b = false ∧ p = 0 ∧ k = 2 ∧ a = 0 then 1212 else 0) +
    (if b = true ∧ p = 1 ∧ k = 3 ∧ a = 0 then 436 else 0) +
    (if b = true ∧ a = 0 ∧ k ≤ 3 then 369*(k-1) else 0)

theorem low_le_block (m a j u k : ℤ) (b : Bool) (hj : 0 ≤ j) (hk : 2 ≤ k) :
    2004*a + (2000-price (m+u-j) b)*(k-1) + 38*(2*k-j-2*a) +
        152*stops (m+u-j) k u a +
        (if b = false ∧ u = 0 ∧ k = 2 ∧ m = 0 ∧ a = 0 ∧ j = 0 then 1212 else 0) +
        (if b = true ∧ u = 1 ∧ k = 3 ∧ m = 0 ∧ a = 0 ∧ j = 0 then 436 else 0) ≤
      blockInt (m+u-j) k a b := by
  unfold blockInt
  have h1 := stops_le (m+u-j) k u a
  have h2 : 38*(2*k-j-2*a) ≤ 65*max 0 (2*k-2*a) := by
    have := le_max_left 0 (2*k-2*a)
    have := le_max_right 0 (2*k-2*a)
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

theorem high_le_block (m a j u k : ℤ) (b : Bool) (hj : 0 ≤ j) (hk : 2 ≤ k) :
    2004*a + (if k = 1 then 0 else 621*(k-1)+65*(2*k-j-2*a)) +
        (if m = 0 ∧ a = 0 ∧ k = 1 ∧ j = 0 then 4 else 0) +
        (if m = 0 ∧ a = 0 ∧ 2 ≤ k ∧ k+j = 3 then 369*(k-1) else 0) ≤
      blockInt (m+u-j) k a b := by
  unfold blockInt
  rw [ite_eq_right (show k ≠ 1 by omega),ite_eq_right (show ¬(m = 0 ∧ a = 0 ∧ k = 1 ∧ j = 0) by omega)]
  have hs := stops_nn (m+u-j) k 0 a
  have hp := price_le (m+u-j) b
  have hpu := price_unaffected (m+u-j)
  have h2 : 65*(2*k-j-2*a) ≤ 65*max 0 (2*k-2*a) := by
    have := le_max_right 0 (2*k-2*a)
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

/-- The amount a block may need per unit height: for one nontrivial heavy class its row
of the integration table (and `0.004` with three or more isolates), otherwise
`blockInt` in thousandths. -/
def blockNeed (p k a : ℤ) (b : Bool) : ℝ :=
  if k = 1 then 2.004*(a:ℝ) + ((oneRow p a : ℤ):ℝ)/100000000 + (if a = 0 ∧ 3 ≤ p then 0.004 else 0)
  else ((blockInt p k a b : ℤ):ℝ)/1000

/-- The need at each height is at most the need of the block. -/
theorem need_le_block (m a j u p k : ℤ) (b : Bool) (hm : 0 ≤ m) (ha : 0 ≤ a) (hj : 0 ≤ j)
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
    blockNeed p k a b := by
  subst hp
  unfold blockNeed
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
      have h := low_le_block m a j u k b hj (by omega)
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
      have h := high_le_block m a j u k b hj (by omega)
      rw [ite_eq_right hk1] at h
      have hR := (Int.cast_le (R := ℝ)).mpr h
      linarith

end Reservations.Paths.Rank

namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H S T : Labels q.final.card} {J : Finset (Piece n)}

/-- The amount beyond the two rank prices that the counted marks need at height `t`, in
the three cases of the draft. `b` marks an affected block. -/
def markNeed (H : Labels q.final.card) (J : Finset (Piece n)) (b : Bool) (t : ℝ) : ℝ :=
  let m : ℤ := (q.countedIsolates J t).card
  let a := q.spare H J
  let k : ℤ := (q.heavyClasses H J).card
  let j : ℤ := (q.uncountedHeavy J t).card
  let u : ℤ := (q.uncounted J t).card
  if u ≤ 1 then
    (if k = 1 then 2.004*(a:ℝ) + ((max 0 (Paths.Rank.lossOne m a j u) : ℤ):ℝ)/100000000
    else ((2004*a + (2000-Paths.Rank.price (m+u-j) b)*(k-1) + 38*(2*k-j-2*a) +
        152*Paths.Rank.stops (m+u-j) k u a +
        (if b = false ∧ u = 0 ∧ k = 2 ∧ m = 0 ∧ a = 0 ∧ j = 0 then 1212 else 0) +
        (if b = true ∧ u = 1 ∧ k = 3 ∧ m = 0 ∧ a = 0 ∧ j = 0 then 436 else 0) : ℤ):ℝ)/1000)
  else ((2004*a + (if k = 1 then 0 else 621*(k-1)+65*(2*k-j-2*a)) +
        (if m = 0 ∧ a = 0 ∧ k = 1 ∧ j = 0 then 4 else 0) +
        (if m = 0 ∧ a = 0 ∧ 2 ≤ k ∧ k+j = 3 then 369*(k-1) else 0) : ℤ):ℝ)/1000

/-- At every height the need of an active block with at least three terminals is at most
the need of the block, `Rank.blockNeed p k a b`, with `p` isolates, `k` nontrivial heavy
classes and `a` spare terminals: the rows of the integration table are mutually exclusive
within a block. -/
theorem markNeed_le (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hk : 1 ≤ (q.heavyClasses H J).card) (ht : 3 ≤ (q.terminals J).card) (b : Bool) (t : ℝ) :
    q.markNeed H J b t ≤ Paths.Rank.blockNeed (q.isolates J).card (q.heavyClasses H J).card
      (q.spare H J) b := by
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
  exact Paths.Rank.need_le_block _ _ _ _ _ _ b (by positivity) ha (by positivity)
    (by exact_mod_cast hjle) (by omega) (by exact_mod_cast hk) (fun _ => by omega) par
    (fun h _ => by have := iso h; omega)

namespace Orientation
variable {q} (o : q.Orientation H J) (a : q.Assignments J S)

include a in
/-- At least two uncounted terminals, with the small-image exclusion discharged. -/
theorem many_exits_free (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) {t : ℝ}
    (hu : 2 ≤ (q.uncounted J t).card) (hq : 1 ≤ (q.heavyClasses H J).card) :
    let m : ℤ := (q.countedIsolates J t).card
    let a := q.spare H J
    let k : ℤ := (q.heavyClasses H J).card
    let j : ℤ := (q.uncountedHeavy J t).card
    1.25*count (q.marked J) (q.height J) t ≤
      0.832*rank H (o.edges t) + (Paths.Direct.second:ℝ)*rank (H ∪ S) (o.edges t) +
      ((2004*a + (if k = 1 then 0 else 621*(k-1)+65*(2*k-j-2*a)) +
        (if m = 0 ∧ a = 0 ∧ k = 1 ∧ j = 0 then 4 else 0) +
        (if m = 0 ∧ a = 0 ∧ 2 ≤ k ∧ k+j = 3 then 369*(k-1) else 0) : ℤ):ℝ)/1000 :=
  o.many_exits a hj hh hu hq (o.imageOK hj hh a t)

include a in
/-- The marks at one height are paid by the two direct ranks and `markNeed`. -/
theorem mark_height (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hq : 1 ≤ (q.heavyClasses H J).card) (ht : 2 ≤ (q.terminals J).card) (b : Bool)
    (size : ∀ t : ℝ, b = true → 8 ≤ (q.terminals J).card + (q.uncounted J t).card)
    (bridge : ∀ t : ℝ, (q.uncounted J t).card = 1 → (q.uncountedHeavy J t).card = 0 →
      (q.terminals J).card ≤ 5 →
      ¬(q.spare H J = 2 ∧ (q.countedIsolates J t).card = 0 ∧ (q.heavyClasses H J).card = 1) →
      1 ≤ (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card) (t : ℝ) :
    1.25*count (q.marked J) (q.height J) t ≤
      0.832*rank H (o.edges t) + (Paths.Direct.second:ℝ)*rank (H ∪ S) (o.edges t) +
      q.markNeed H J b t := by
  unfold markNeed
  dsimp only
  by_cases hu : ((q.uncounted J t).card:ℤ) ≤ 1
  · rw [ite_eq_left hu]
    have hu' : (q.uncounted J t).card ≤ 1 := by exact_mod_cast hu
    by_cases hk : ((q.heavyClasses H J).card:ℤ) = 1
    · rw [ite_eq_left hk]
      have hk' : (q.heavyClasses H J).card = 1 := by exact_mod_cast hk
      have h := o.single_class a hj hh hu' hk' ht
        (fun e1 e2 e3 e4 => bridge t e1 e2 e3 (fun h => e4 ⟨h.1,h.2.1⟩))
      linarith
    · rw [ite_eq_right hk]
      have hk2 : 2 ≤ (q.heavyClasses H J).card := by
        have : (q.heavyClasses H J).card ≠ 1 := fun h => hk (by exact_mod_cast h)
        omega
      have h := o.several_classes a hj hh hu' hk2 ht b (size t)
        (fun e1 e2 e3 => bridge t e1 e2 e3 (fun h => by omega))
      exact h
  · rw [ite_eq_right hu]
    have hu2 : 2 ≤ (q.uncounted J t).card := by
      have : ¬(q.uncounted J t).card ≤ 1 := fun h => hu (by exact_mod_cast h)
      omega
    exact o.many_exits_free a hj hh hu2 hq

include o a in
/-- Integrating over heights: any constant `fee` above `markNeed` at every height pays the
marks of the block and the star debts, as in `Orientation.integrated`. -/
theorem marks_integrated (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hh : Forest H (q.heavyPool J))
    (hT : Covers T (q.blockEdges J) H q.cap)
    (g : Paths.Graphic.Setting (q.blockEdges J) H S (q.directEdges H J))
    (debt : Vec q.final.card) (hs : ∀ e ∈ S, debt e ≤ q.cap e)
    (hc : ∀ e ∈ S, debt e ≤ Paths.Price.cap)
    (hk : 1 ≤ (q.heavyClasses H J).card) (ht : 2 ≤ (q.terminals J).card) (b : Bool)
    (size : ∀ t : ℝ, b = true → 8 ≤ (q.terminals J).card + (q.uncounted J t).card)
    (bridge : ∀ t : ℝ, (q.uncounted J t).card = 1 → (q.uncountedHeavy J t).card = 0 →
      (q.terminals J).card ≤ 5 →
      ¬(q.spare H J = 2 ∧ (q.countedIsolates J t).card = 0 ∧ (q.heavyClasses H J).card = 1) →
      1 ≤ (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card)
    (fee : ℝ) (hfee : ∀ t : ℝ, 0 < t → t ≤ Column.ell → q.markNeed H J b t ≤ fee) :
    1.25*(∑ U ∈ q.marked J, q.height J U)+(∑ e ∈ S, debt e) ≤
      (∑ e ∈ T \ H, q.cap e) + q.directBudget J + (Column.ell:ℝ)*fee :=
  o.integrated hx hq hj hT g debt hs hc fee fun t h0 hl => by
    have h := o.mark_height a hj hh hk ht b size bridge t
    have hf := hfee t h0 hl
    dsimp only [Orientation.edges] at h
    linarith

include o a in
/-- The marks and star debts of an active block with at least three terminals are paid by
the covering tree, the direct budget and `ℓ` times the need of the block. -/
theorem marks_block (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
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
      (Column.ell:ℝ)*Paths.Rank.blockNeed (q.isolates J).card (q.heavyClasses H J).card
        (q.spare H J) b :=
  o.marks_integrated a hx hq hj hh hT g debt hs hc hk (by omega) b size bridge _
    (fun t _ _ => q.markNeed_le hj hh hk ht b t)

end Orientation
end Reservations.Bands.Region.Schedule
