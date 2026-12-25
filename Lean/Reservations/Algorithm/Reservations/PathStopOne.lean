import Reservations.PathOwnerBridge

/-!
# The special block needs at most one stop

The draft gives the special block (every terminal counted, `a = 0`, `p = q = 2`) an extra stop
credit `0.152` because "no owner is possible there" (line 2612). The proof below uses the weaker
condition that at most one stop occurs. The previously proposed example in `owner_config.py`
has q = 1 and a = 2, outside the special case.
With at most one stop the main-stop reserve `4ε` still pays the stop and the whole credit
`0.152ℓ·3`, by `0.152ℓ ≤ ε`. So the reserve needs only `s ≤ 1` in the special block
(`stop_reserve_one`, `block_budget_stopsU1`).
-/
noncomputable section
namespace Reservations.Paths.Price
open Column

/-- `stop_reserve_u` with at most one stop in the special block. -/
theorem stop_reserve_one (p q u a s : ℤ) (hq : 1 ≤ q) (hs0 : 0 ≤ s) (hsp : s ≤ p)
    (hsi : s ≤ stopNum p*(q-1))
    (hspecial : u = 0 → a = 0 → p = 2 → q = 2 → s ≤ 1) :
    eps*s + 0.152*ell*(Rank.stops p q u a) ≤ stopRate p*eps*(q-1) := by
  obtain ⟨-,-,-,-,h152,-⟩ := ends
  have heps : 0 ≤ eps := by unfold eps; norm_num
  have hint : s + Rank.stops p q u a ≤ stopNum p*(q-1) := by
    unfold Rank.stops stopNum at *
    split_ifs at * <;> omega
  have hst := Rank.stops_nn p q u a
  have hintQ : ((s:ℚ) + (Rank.stops p q u a : ℚ)) ≤ (stopNum p : ℚ)*((q:ℚ)-1) := by
    exact_mod_cast hint
  have hstQ : (0:ℚ) ≤ (Rank.stops p q u a : ℚ) := by exact_mod_cast hst
  rw [stopRate_eq]
  have k1 := mul_le_mul_of_nonneg_right h152 hstQ
  have k2 := mul_le_mul_of_nonneg_left hintQ heps
  nlinarith

end Reservations.Paths.Price

namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H S T : Labels q.final.card} {J : Finset (Piece n)}

namespace Orientation
variable {q} (o : q.Orientation H J) (a : q.Assignments J S)

include o a in
/-- `block_budget` with the actual main stops `s` in place of the reserve: the reserve
also pays the stop credit `0.152ℓ·stops` of the mark deductions. What remains of the
block need is the end deduction and the table shortfalls. -/
theorem block_budget_stopsU1 (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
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
      (Column.ell:ℝ)*(Paths.Rank.blockNeedU (q.isolates J).card (q.heavyClasses H J).card
          ((q.terminals J \ q.marked J).card) (((q.terminals J \ q.marked J) \ q.isolates J).card)
          (q.spare H J) b -
        (2.004*(q.spare H J:ℝ) + (2 - (Paths.Rank.price (q.isolates J).card b:ℝ)/1000)*
          (((q.heavyClasses H J).card:ℝ)-1)) -
        0.152*(Paths.Rank.stops (q.isolates J).card (q.heavyClasses H J).card
          ((q.terminals J \ q.marked J).card) (q.spare H J):ℝ)) := by
  have h := o.block_budgetU a hx hq hj hh hT g debt hs hc hk ht b size bridge
  have hr := (Rat.cast_le (K := ℝ)).mpr (Paths.Price.stop_reserve_one ((q.isolates J).card:ℤ)
    ((q.heavyClasses H J).card:ℤ) ((q.terminals J \ q.marked J).card) (q.spare H J) s (by exact_mod_cast hk) hs0 hsp hsi
    (fun hu ha hp hq' => hspecial (by exact_mod_cast hu) ha hp hq'))
  push_cast at hr h ⊢
  linarith

end Orientation
end Reservations.Bands.Region.Schedule
