import Reservations.OnFlowsPrice

/-!
# The sweep price with an advance vector

`sweep_price_bound` asks for a price of the cheapest supplementary column at
every positive wall row whose cut exceeds `2 + η`. For rule (iii) the draft
instead buys auxiliary volume in advance, enough for every admissible test at
the wall, so those rows never buy a supplementary column. Here the price is
only needed at rows that are still deficient after the advance vector:

* `Program.supply_deficit`: a positive supplementary purchase at a row implies
  that the scaled incoming mass plus the advance vector's coverage of that row
  is below one (all lost portions are restored first);
* `Program.supply_cost_adv`, `sweep_price_bound_adv`: the supplementary price
  bound needs the unit price only at such rows;
* `Diagram.OnFlows.of_prices_adv`: `OnFlows.of_prices` with an arbitrary
  nonnegative advance vector `v`, whose cost enters the scalar inequality.

A row covered by the advance vector is one where
`incoming + (incidence *ᵥ v) row ≥ 1`; this holds at every admissible row of a
rule (iii) wall once the purchases of `TwoChainPairing` give it its deficit.
-/
noncomputable section
namespace Reservations.Purchase.Offer.PrimaryFlow
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 2000000

variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
   {F : Offer n I P C} {H : Cells (Cities n) V} {x c : Edge n → ℝ} {s : I → ℝ}
   [Fintype I] [DecidableEq I] [∀ q, DecidableEq (V q)] [Fintype C]
   {A : PrimaryFlow F x c s} (D : Diagram F H)
   {S : ∀ q, Finset (Test (V q))} {z : ℝ} {y : Rows S ⊕ Dir I → ℝ}

variable [Fintype P]

namespace Program
variable (Q : A.Program H S z y) [LinearOrder Q.events]

/-- A positive supplementary purchase happens only at a row that is still deficient after
the initial purchases: its scaled incoming mass plus their coverage is below one. -/
theorem supply_deficit (_ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) (ord : Q.Ordered D)
    {t : Q.events} {j : C} (hj : t.val.2 = .inr j) (pos : 0 < Q.scan.buy t) :
    incoming x F.root (factor z) (inner H t.val.1) (outer H t.val.1) +
      (incidence S (F.arcs H) F.target *ᵥ Q.initial) (.inl t.val.1) < 1 := by
  obtain ⟨⟨⟨q,X⟩,b⟩,hy,one,off⟩ := t
  simp only at hj
  subst hj
  set t : Q.events := ⟨(⟨q,X⟩,.inr j),hy,one,off⟩
  have c1 := A.comparison H S hx hz q X
  rw [← removed,← A.exactly H X.val] at c1
  have c2 : A.baseRow H S z Q.initial (.inl ⟨q,X⟩) =
      (incidence S (F.arcs H) F.target *ᵥ A.start z) (.inl ⟨q,X⟩) +
        (incidence S (F.arcs H) F.target *ᵥ Q.initial) (.inl ⟨q,X⟩) := by
    rw [baseRow,mulVec_add,Pi.add_apply]
  have c3 : (∑ k ∈ A.losses H X.val, A.weight k) ≤
      Q.scan.through Q.scan.buy t (fun b => b.isLeft ∧ Q.scan.enters (Q.scan.row t) b) := by
    have e := Q.scan.earlier_sum pos ((A.losses H X.val).map ⟨Sum.inl,Sum.inl_injective⟩)
      (fun b => b.isLeft ∧ Q.scan.enters (Q.scan.row t) b) ?_
    · rw [sum_map] at e
      exact e
    intro b hb
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hb
    refine ⟨⟨rfl,A.entry H X.val hk⟩,⟨⟨(⟨q,X⟩,.inl k),hy,one,hk⟩,?_,rfl,rfl⟩⟩
    obtain ⟨v,hv⟩ := Diagram.tail_ne D k.1
    exact ord.labels ⟨(⟨q,X⟩,.inl k),hy,one,hk⟩ t rfl
      ⟨empty_subset _,fun h => notMem_empty v (h hv)⟩
  have c4 : Q.scan.through Q.scan.buy t (fun b => b.isLeft ∧ Q.scan.enters (Q.scan.row t) b) ≤
      Q.scan.before Q.scan.buy t (Q.scan.enters (Q.scan.row t)) := by
    unfold Heads.Scan.through Heads.Scan.before
    refine sum_le_sum fun u _ => ?_
    by_cases hu : u = t
    · subst hu
      simp [t,Program.scan]
    by_cases h : u ≤ t ∧ (Q.scan.atom u).isLeft ∧ Q.scan.enters (Q.scan.row t) (Q.scan.atom u)
    · rw [ite_eq_left h,ite_eq_left ⟨lt_of_le_of_ne h.1 hu,h.2.2⟩]
    · rw [ite_eq_right (by tauto)]
      split_ifs
      · exact Q.scan.nonneg u
      · exact le_rfl
  have c5 := Q.scan.stop pos
  rw [Q.scan.increment (Q.scan.hit t)] at c5
  change A.baseRow H S z Q.initial (.inl ⟨q,X⟩) + _ ≤ 1 at c5
  change incoming x F.root (factor z) (H.expand X.val.inside) (H.expand X.val.outside) +
    (incidence S (F.arcs H) F.target *ᵥ Q.initial) (.inl ⟨q,X⟩) < 1
  linarith only [c1,c2,c3,c4,c5,pos]

/-- The supplementary purchases cost at most the unit price of each node and wall cell
times its volume bound, given unit prices for the cheapest columns only at large walls
whose rows are still deficient after the initial purchases. -/
theorem supply_cost_adv (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) (la : Laminar y) (ord : Q.Ordered D)
    (unit : P × Finset (Cities n) → ℝ) (nn : ∀ k, 0 ≤ unit k)
    (price : ∀ r : Rows S, 0 < y (.inl r) → r.snd.val.wallSize = 1 →
      2 + Retention.eta z < cutSum (splitPoint x F.root) (outer H r \ inner H r) →
      incoming x F.root (factor z) (inner H r) (outer H r) +
        (incidence S (F.arcs H) F.target *ᵥ Q.initial) (.inl r) < 1 →
      ∀ j ∈ Q.add r, Diagram.costs F c j ≤ unit (r.fst,outer H r \ inner H r)) :
    Q.supplyCost ≤ ∑ k ∈ wallKeys H S y, unit k * volumeCap x F.root z k.2 := by
  have step : Q.supplyCost ≤
      ∑ t, ∑ k ∈ wallKeys H S y, if Q.atWall k.1 k.2 t then unit k * Q.scan.buy t else 0 := by
    refine sum_le_sum fun t _ => ?_
    obtain ⟨⟨r,b⟩,hy,one,off⟩ := t
    cases b with
    | inl l => simp [Program.scan,atWall]
    | inr j =>
      have mem : (r.fst,outer H r \ inner H r) ∈ wallKeys H S y :=
        mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hy,one⟩,rfl⟩
      rw [sum_eq_single_of_mem _ mem (fun k _ ne => by
        refine ite_eq_right fun h => ne ?_
        obtain ⟨_,h1,h2⟩ := h
        change r.fst = k.1 at h1
        change outer H r \ inner H r = k.2 at h2
        rw [h1,h2])]
      have hw : Q.atWall r.fst (outer H r \ inner H r) ⟨(r,.inr j),hy,one,off⟩ := by
        unfold atWall
        exact ⟨by simp [Program.scan],rfl,rfl⟩
      rw [ite_eq_left hw]
      simp only [Program.scan,Sum.isLeft_inr,Bool.false_eq_true,↓reduceIte]
      rcases (Q.scan.nonneg ⟨(r,.inr j),hy,one,off⟩).eq_or_lt with z0|pos
      · change _ * Q.scan.buy _ ≤ _ * Q.scan.buy _
        rw [← z0]
        simp
      · have large := Q.supply_large D ok hx hz ord (t := ⟨(r,.inr j),hy,one,off⟩) rfl pos
        have short := Q.supply_deficit D ok hx hz ord (t := ⟨(r,.inr j),hy,one,off⟩) rfl pos
        exact mul_le_mul_of_nonneg_right (price r hy one large short j off) pos.le
  refine step.trans ?_
  rw [sum_comm]
  refine sum_le_sum fun k hk => ?_
  unfold wallKeys at hk
  obtain ⟨r,hr,hk⟩ := mem_image.mp hk
  obtain ⟨_,hy,one⟩ := mem_filter.mp hr
  obtain ⟨ne,last⟩ := wall_cell D one
  subst hk
  have vol := Q.supply_volume D ok hx hz la ord r.fst _ ne last
  have eq : (∑ t, if Q.atWall (r.fst,outer H r \ inner H r).1 (r.fst,outer H r \ inner H r).2 t
      then unit (r.fst,outer H r \ inner H r) * Q.scan.buy t else 0) =
      unit (r.fst,outer H r \ inner H r) *
        Q.scan.totalOn (Q.atWall r.fst (outer H r \ inner H r)) := by
    unfold Heads.Scan.totalOn
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  rw [eq]
  exact mul_le_mul_of_nonneg_left vol (nn _)

end Program

variable {D}
variable (A) (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))

/-- The price of the corrected sweep with an advance vector `v`: unit prices for the
cheapest supplementary columns are needed only at rows that `v` leaves deficient. -/
theorem sweep_price_bound_adv (vir : D.Virtual) (lam : D.Nested)
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) (la : Laminar y)
    (v : C → ℝ) (nn : 0 ≤ v) (m : I → ℝ)
    (unit : Finset (Cities n) → ℝ) (unn : ∀ U, 0 ≤ unit U)
    (price : ∀ l, 0 < A.weight l → Diagram.costs F c (A.column l) ≤ unit (D.tail l.1))
    (wall : P × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wall k)
    (supply : ∀ r : Rows S, 0 < y (.inl r) → r.snd.val.wallSize = 1 →
      2 + Retention.eta z < cutSum (splitPoint x F.root) (outer H r \ inner H r) →
      incoming x F.root (factor z) (inner H r) (outer H r) +
        (incidence S (F.arcs H) F.target *ᵥ v) (.inl r) < 1 →
      Diagram.costs F c (A.least D ok r) ≤ wall (r.fst,outer H r \ inner H r)) :
    (A.sweep D ok y hx hz v nn).balance m ≤
      (Column.J:ℝ)*A.loss m + (∑ U ∈ Program.tails D, unit U * Program.volumeCap x F.root z U) +
        (∑ k ∈ wallKeys H S y, wall k * Program.volumeCap x F.root z k.2) +
        Diagram.costs F c ⬝ᵥ v := by
  have h := A.sweep_bound ok vir lam hx hz la v nn m unit unn price
  let Q := A.choose D ok z y v nn
  let _ := Q.order D
  have hs := Q.supply_cost_adv D ok hx hz la (Q.by_order D) wall wnn (by
    intro r hy one large short j hj
    rw [mem_singleton.mp hj]
    exact supply r hy one large short)
  exact h.trans (by linarith only [hs])

end Reservations.Purchase.Offer.PrimaryFlow

namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 2000000

variable {n : ℕ}
variable {c x : Vec n} {B : Bands c x} {hx : x ∈ subtourLP n}
  {L : B.Schedules hx} {K₀ : Finset (Label n)}

/-- `OnFlows` from the diagram data, the virtual-tree properties, an advance vector `v`,
unit prices for restorations and for the supplementary columns at the rows that `v`
leaves deficient, and the scalar price inequality including the cost of `v`. -/
theorem OnFlows.of_prices_adv {a : Grid.CommonLinks L K₀} {tab : Retention.Table} {z : ℝ}
    (hz : z ∈ Set.Ioo (0:ℝ) 1)
    {P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n (Fin a.count) P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype C] [Fintype P] [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
    {S : ∀ p, Finset (Test (V p))}
    (ok : D.Admissible) (lam : D.Nested)
    (size : a.count + 1 = n) (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (good : ∀ j, (F.buy j).Good c a.least) (off : ∀ i, ¬(a.least i).IsDiag)
    (tree : Original F.buy a.least Set.univ)
    (pool : PrimaryFlow F x c a.s) (est : D.ProjAt c) (vir : D.Virtual)
    (v : C → ℝ) (vnn : 0 ≤ v)
    (unit : Finset (Cities n) → ℝ) (unn : ∀ U, 0 ≤ unit U)
    (price : ∀ l, 0 < pool.weight l → costs F c (pool.column l) ≤ unit (D.tail l.1))
    (wall : P × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wall k)
    (supply : ∀ r : Rows S, r.snd.val.wallSize = 1 →
      2 + Retention.eta z < cutSum (splitPoint x F.root) (outer H r \ inner H r) →
      incoming x F.root (PrimaryFlow.factor z) (inner H r) (outer H r) +
        (incidence S (F.arcs H) F.target *ᵥ v) (.inl r) < 1 →
      costs F c (pool.least D all r) ≤ wall (r.fst,outer H r \ inner H r))
    (final : (Column.J:ℝ)*pool.loss a.ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails D, unit U * PrimaryFlow.Program.volumeCap x F.root z U) +
      (∑ k ∈ allWallKeys H S, wall k * PrimaryFlow.Program.volumeCap x F.root z k.2) +
      costs F c ⬝ᵥ v ≤ (Column.J:ℝ)*tab.value z) :
    OnFlows a tab z := by
  refine .diagram D ok lam size all good off tree pool ?_ est
  intro _ y _ la
  refine ⟨pool.sweep D all y hx hz v vnn,?_⟩
  have h := pool.sweep_price_bound_adv all vir lam hx hz la v vnn a.ledger.m unit unn price
    wall wnn (fun r _ one large short => supply r one large short)
  have sub : PrimaryFlow.wallKeys H S y ⊆ allWallKeys H S := by
    intro k hk
    unfold PrimaryFlow.wallKeys at hk
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hr).2.2⟩,rfl⟩
  have mono : (∑ k ∈ PrimaryFlow.wallKeys H S y,
      wall k * PrimaryFlow.Program.volumeCap x F.root z k.2) ≤
      ∑ k ∈ allWallKeys H S, wall k * PrimaryFlow.Program.volumeCap x F.root z k.2 := by
    refine sum_le_sum_of_subset_of_nonneg sub fun k hk _ => ?_
    unfold allWallKeys at hk
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hk
    obtain ⟨ne,last⟩ := PrimaryFlow.wall_cell D (mem_filter.mp hr).2
    exact mul_nonneg (wnn _) (volumeCap_nonneg hx F.root hz ne last)
  linarith only [h,mono,final]

/-- With no large walls, as when no special wall is retained (every retained wall cell has
excess at most `η`), no supplementary column is ever bought: `OnFlows` needs no wall prices
and no advance vector. -/
theorem OnFlows.of_prices_small {a : Grid.CommonLinks L K₀} {tab : Retention.Table} {z : ℝ}
    (hz : z ∈ Set.Ioo (0:ℝ) 1)
    {P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n (Fin a.count) P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype C] [Fintype P] [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
    {S : ∀ p, Finset (Test (V p))}
    (ok : D.Admissible) (lam : D.Nested)
    (size : a.count + 1 = n) (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (good : ∀ j, (F.buy j).Good c a.least) (off : ∀ i, ¬(a.least i).IsDiag)
    (tree : Original F.buy a.least Set.univ)
    (pool : PrimaryFlow F x c a.s) (est : D.ProjAt c) (vir : D.Virtual)
    (unit : Finset (Cities n) → ℝ) (unn : ∀ U, 0 ≤ unit U)
    (price : ∀ l, 0 < pool.weight l → costs F c (pool.column l) ≤ unit (D.tail l.1))
    (small : ∀ r : Rows S, r.snd.val.wallSize = 1 →
      cutSum (splitPoint x F.root) (outer H r \ inner H r) ≤ 2 + Retention.eta z)
    (final : (Column.J:ℝ)*pool.loss a.ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails D, unit U * PrimaryFlow.Program.volumeCap x F.root z U) ≤
      (Column.J:ℝ)*tab.value z) :
    OnFlows a tab z :=
  OnFlows.of_prices hz D ok lam size all good off tree pool est vir unit unn price
    (fun _ => 0) (fun _ => le_rfl)
    (fun r one large => absurd (small r one) (not_le.mpr large))
    (by simp only [zero_mul,sum_const_zero,add_zero]; exact final)

end Reservations.Purchase.Offer.Diagram
