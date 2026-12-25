import Reservations.PathHeightFee

/-!
# The block budget of an active block (draft, path:surplus)

With `R = 1+L-ε` the terminal budget `R(t_J-2)` of a block with `p` isolates, `q`
nontrivial heavy classes and `a` spare terminals (`t_J = p+2q+a`) pays exactly one unit
per covering-tree link (`p+q-1`), `2La` for initial failures, `4L(q-1)` for main
contacts and `(L-ε)p` for isolate allocations, leaving the surplus
`(1-L-ε)a + (1-2L-2ε)(q-1)`. By the rank-rate table the surplus also pays the mark
deductions `ℓ(2.004a+(2-λ_q)(q-1))`, the main stops `iε(q-1)` (`i = 0,1,4` for
`p = 0,1,≥2`) and `C_s(q-1)` in affected blocks, leaving `A_E` per spare terminal.
-/
namespace Reservations.Paths.Price
open Column

/-- The number of main stops charged per heavy class beyond the first. -/
def stopRate (p : ℤ) : ℚ := if p = 0 then 0 else if p = 1 then 1 else 4

theorem R_eq : R = 1 + L - eps := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,hR,-⟩ := parameters
  exact hR

/-- The rank-rate table: the per-class surplus covers the deductions of each price. -/
theorem two_nn (p : ℤ) (b : Bool) :
    0 ≤ two (if b then 1 else 0) (stopRate p) ((Rank.price p b : ℚ)/1000) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := rank_rates
  unfold stopRate Rank.price
  rcases b with _|_
  · by_cases h0 : p = 0
    · simp only [h0,ite_true]
      convert h1 using 2 <;> norm_num
    · by_cases h1' : p = 1
      · simp only [h1',ite_true,one_ne_zero,ite_false]
        convert h2 using 2
        all_goals norm_num
      · simp only [h0,h1',ite_false]
        convert h3 using 2
        all_goals norm_num
  · by_cases h0 : p = 0
    · simp only [h0,ite_true]
      convert h4 using 2
      norm_num
    · by_cases h1' : p = 1
      · simp only [h1',ite_true,one_ne_zero,ite_false]
        convert h5 using 2
        norm_num
      · simp only [h0,h1',ite_false]
        convert h6 using 2
        all_goals norm_num

/-- path:surplus as an exact identity. -/
theorem surplus_eq (p q a : ℚ) :
    R*(p+2*q+a-2) = (p+q-1) + 2*L*a + 4*L*(q-1) + (L-eps)*p +
      ((1-L-eps)*a + (1-2*L-2*eps)*(q-1)) := by
  rw [R_eq]
  ring

/-- The block budget pays the links, the pendant reserves, the mark deductions, the
main stops and the affected charge, and leaves `A_E` per spare terminal. -/
theorem block_surplus (p q a : ℤ) (b : Bool) (hq : 1 ≤ q) :
    ((p+q-1 : ℤ):ℚ) + 2*L*a + 4*L*(q-1) + (L-eps)*p +
      ell*(2.004*a + (2 - (Rank.price p b : ℚ)/1000)*(q-1)) +
      (stopRate p*eps + (if b then cs else 0))*(q-1) + ae*a ≤
    R*((p+2*q+a-2 : ℤ):ℚ) := by
  have key : R*((p+2*q+a-2 : ℤ):ℚ) - (((p+q-1 : ℤ):ℚ) + 2*L*a + 4*L*(q-1) + (L-eps)*p +
      ell*(2.004*a + (2 - (Rank.price p b : ℚ)/1000)*(q-1)) +
      (stopRate p*eps + (if b then cs else 0))*(q-1) + ae*a) =
      ((q:ℚ)-1) * two (if b then 1 else 0) (stopRate p) ((Rank.price p b : ℚ)/1000) := by
    rw [R_eq]
    unfold two ae
    rcases b with _|_ <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;> ring
  have hq' : (0:ℚ) ≤ (q:ℚ)-1 := by
    have : (1:ℚ) ≤ q := by exact_mod_cast hq
    linarith
  have := mul_nonneg hq' (two_nn p b)
  linarith

theorem ae_ge : 2*eps ≤ ae := by
  obtain ⟨-,-,-,h,-⟩ := ends
  exact h

/-- The number of main stops allowed per heavy class beyond the first, as an integer. -/
def stopNum (p : ℤ) : ℤ := if p = 0 then 0 else if p = 1 then 1 else 4

theorem stopRate_eq (p : ℤ) : stopRate p = (stopNum p : ℚ) := by
  unfold stopRate stopNum
  split_ifs <;> norm_num

/-- The main-stop reserve `iε(q-1)` pays the stops that occur (at most one per isolate,
none at `a = 0`, `p = q = 2` where no owner is possible) and the stop credit
`0.152ℓ·stops` used by the mark deductions, since `0.152ℓ ≤ ε`. -/
theorem stop_reserve (p q a s : ℤ) (hq : 1 ≤ q) (hs0 : 0 ≤ s) (hsp : s ≤ p)
    (hsi : s ≤ stopNum p*(q-1)) (hspecial : a = 0 → p = 2 → q = 2 → s = 0) :
    eps*s + 0.152*ell*(Rank.stops p q 0 a) ≤ stopRate p*eps*(q-1) := by
  obtain ⟨-,-,-,-,h152,-⟩ := ends
  have heps : 0 ≤ eps := by unfold eps; norm_num
  have hint : s + Rank.stops p q 0 a ≤ stopNum p*(q-1) := by
    unfold Rank.stops stopNum at *
    split_ifs at * <;> omega
  have hst := Rank.stops_nn p q 0 a
  have hintQ : ((s:ℚ) + (Rank.stops p q 0 a : ℚ)) ≤ (stopNum p : ℚ)*((q:ℚ)-1) := by
    exact_mod_cast hint
  have hstQ : (0:ℚ) ≤ (Rank.stops p q 0 a : ℚ) := by exact_mod_cast hst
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

/-- A cyclic block is connected through its own edges. -/
theorem cyclic_block_connected (hj : J ∈ q.cyclic) :
    connectedOn (q.indexed (H ∪ q.blockEdges J)) J := by
  have hb := (mem_filter.mp hj).2
  have hs := q.blocks.sub _ (mem_filter.mp hj).1
  intro u hu v hv
  refine propagate_reachable (hb.connected u hu v hv)
    (fun w => (Exposure.remaining (q.indexed (H ∪ q.blockEdges J)) J).Reachable u w)
    (SimpleGraph.Reachable.refl _) ?_
  intro w z hw hwz
  obtain ⟨he,hwJ,hzJ⟩ := hwz
  obtain ⟨i,rfl⟩ := q.U_onto (hs hwJ)
  obtain ⟨j,rfl⟩ := q.U_onto (hs hzJ)
  have hf := q.mem_F.mpr he
  have hbk : s(i,j) ∈ q.blockEdges J := by
    refine mem_filter.mpr ⟨hf,fun k hk => ?_⟩
    rcases Sym2.mem_iff.mp hk with rfl|rfl
    · exact hwJ
    · exact hzJ
  have ha : (q.indexed (H ∪ q.blockEdges J)).Adj (q.U i) (q.U j) :=
    q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨mem_union_right _ hbk,fun h => he.ne (congrArg q.U h)⟩)
  exact hw.trans (SimpleGraph.Adj.reachable (show (Exposure.remaining
    (q.indexed (H ∪ q.blockEdges J)) J).Adj (q.U i) (q.U j) from ⟨ha,hwJ,hzJ⟩))

/-- The covering-tree links of a cyclic block: `Y_J = p+q-1`. -/
theorem block_rank (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) :
    rank H (q.blockEdges J) = ((q.heavyClasses H J).card:ℝ) + (q.isolates J).card - 1 := by
  have hH : H ⊆ q.blockEdges J := hh.sub.trans inter_subset_right
  rw [q.local_rank (q.blocks.sub _ (mem_filter.mp hj).1) hH Subset.rfl]
  have hc := q.component_count hj hh
  have hne : J.Nonempty := by
    have := (mem_filter.mp hj).2.size
    exact card_pos.mp (by omega)
  have h1 := clusters_all (q.cyclic_block_connected (H := H) hj) hne
  unfold componentRank
  rw [hc,h1,card_singleton]
  push_cast
  ring

namespace Orientation
variable {q} (o : q.Orientation H J) (a : q.Assignments J S)

include o a in
/-- The block budget pays the covering-forest deficit `Y_J - C_max(J)` of an active block
after the mark credit, together with the pendant reserves `2La`, `4L(q-1)`, `(L-ε)p`,
the main stops and the affected charge, and leaves `A_E` per spare terminal. What remains
is the direct budget and `ℓ` times the part of the block need beyond the deductions
`2.004a+(2-λ_q)(q-1)`: the end deductions, further stops and the table shortfalls. -/
theorem block_budget (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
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
      (Column.ell:ℝ)*(Paths.Rank.blockNeed (q.isolates J).card (q.heavyClasses H J).card
          (q.spare H J) b -
        (2.004*(q.spare H J:ℝ) + (2 - (Paths.Rank.price (q.isolates J).card b:ℝ)/1000)*
          (((q.heavyClasses H J).card:ℝ)-1))) := by
  have h1 := o.marks_block a hx hq hj hh hT g debt hs hc hk ht b size bridge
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
theorem block_budget_stops (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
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
    (hspecial : q.spare H J = 0 → ((q.isolates J).card:ℤ) = 2 →
      ((q.heavyClasses H J).card:ℤ) = 2 → s = 0) :
    (((T \ H).card:ℝ) - ∑ e ∈ T \ H, q.cap e) +
      (1.25*(∑ U ∈ q.marked J, q.height J U) + ∑ e ∈ S, debt e) +
      (2*(Paths.Price.L:ℝ)*(q.spare H J:ℝ) + 4*(Paths.Price.L:ℝ)*(((q.heavyClasses H J).card:ℝ)-1) +
        ((Paths.Price.L:ℝ)-Paths.Price.eps)*((q.isolates J).card:ℝ) +
        (Paths.Price.eps:ℝ)*s +
        (((if b then Paths.Price.cs else 0 : ℚ)):ℝ)*(((q.heavyClasses H J).card:ℝ)-1) +
        (Paths.Price.ae:ℝ)*(q.spare H J:ℝ)) ≤
    (Column.R:ℝ)*((q.terminals J).card - 2) + q.directBudget J +
      (Column.ell:ℝ)*(Paths.Rank.blockNeed (q.isolates J).card (q.heavyClasses H J).card
          (q.spare H J) b -
        (2.004*(q.spare H J:ℝ) + (2 - (Paths.Rank.price (q.isolates J).card b:ℝ)/1000)*
          (((q.heavyClasses H J).card:ℝ)-1)) -
        0.152*(Paths.Rank.stops (q.isolates J).card (q.heavyClasses H J).card 0 (q.spare H J):ℝ)) := by
  have h := o.block_budget a hx hq hj hh hT g debt hs hc hk ht b size bridge
  have hr := (Rat.cast_le (K := ℝ)).mpr (Paths.Price.stop_reserve ((q.isolates J).card:ℤ)
    ((q.heavyClasses H J).card:ℤ) (q.spare H J) s (by exact_mod_cast hk) hs0 hsp hsi hspecial)
  push_cast at hr h ⊢
  linarith

end Orientation
end Reservations.Bands.Region.Schedule
