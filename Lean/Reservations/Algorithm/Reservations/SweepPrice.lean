import Reservations.SupplyVolume

/-!
# A price bound for the corrected sweep

Supplementary columns are bought only at rows whose wall cut exceeds
`2 + η`: otherwise the full scaled incoming flow is at least one and the
restored portions already meet the row. Grouping the supplementary
purchases by node and wall cell and the restorations by tail cell, the
price of the sweep is at most the signed loss, the advance vector, and
for each group its unit price times `volumeCap`. What remains for the
`pay` field of `Diagram.OnFlows` is to supply the unit prices, the
advance vector and the final summation.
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

/-- The node and wall cell of each positive wall row. -/
def wallKeys (H : Cells (Cities n) V) (S : ∀ q, Finset (Test (V q)))
    (y : Rows S ⊕ Dir I → ℝ) : Finset (P × Finset (Cities n)) :=
  (univ.filter fun r : Rows S => 0 < y (.inl r) ∧ r.snd.val.wallSize = 1).image
    fun r => (r.fst,outer H r \ inner H r)

omit [Fintype I] [DecidableEq I] [Fintype C] [∀ q, DecidableEq (V q)] in
include D in
theorem wall_cell {r : Rows S} (one : r.snd.val.wallSize = 1) :
    (outer H r \ inner H r).Nonempty ∧ Fin.last n ∉ outer H r \ inner H r := by
  obtain ⟨q,X⟩ := r
  obtain ⟨w,hw,hwi⟩ := wall_exists one
  obtain ⟨v,hv⟩ := H.point (H.child q w)
  refine ⟨⟨v,mem_sdiff.mpr ⟨H.expand_iff.mpr ⟨w,hw,(H.found _ _ _).mpr hv⟩,fun hi => ?_⟩⟩,
    fun h => (D.exterior _).mpr rfl ((H.order _ _).mpr (D.below q)
      (H.expand_sub (mem_sdiff.mp h).1))⟩
  obtain ⟨d,hd,hl⟩ := H.expand_iff.mp hi
  rw [(H.found _ _ _).mpr hv] at hl
  cases hl
  exact hwi hd

namespace Program
variable (Q : A.Program H S z y) [LinearOrder Q.events]

/-- A positive supplementary purchase happens only at a wall whose cut exceeds `2 + η`. -/
theorem supply_large (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) (ord : Q.Ordered D)
    {t : Q.events} {j : C} (hj : t.val.2 = .inr j) (pos : 0 < Q.scan.buy t) :
    2 + Retention.eta z < cutSum (splitPoint x F.root) (outer H t.val.1 \ inner H t.val.1) := by
  by_contra! small
  obtain ⟨⟨⟨q,X⟩,b⟩,hy,one,off⟩ := t
  simp only at hj
  subst hj
  set t : Q.events := ⟨(⟨q,X⟩,.inr j),hy,one,off⟩
  have valid : X.val.Valid (D.adj q) := (ok q X.val).mp X.property
  have full := ordinary D hx hz F.root X.val valid small
  unfold shortfall at full
  have big : 1 ≤ incoming x F.root (factor z) (H.expand X.val.inside) (H.expand X.val.outside) := by
    by_contra! h
    have := le_max_right 0 (1 - incoming x F.root (factor z) (H.expand X.val.inside)
      (H.expand X.val.outside))
    rw [full] at this
    linarith
  have c1 := A.comparison H S hx hz q X
  rw [← removed,← A.exactly H X.val] at c1
  have c2 : (incidence S (F.arcs H) F.target *ᵥ A.start z) (.inl ⟨q,X⟩) ≤
      A.baseRow H S z Q.initial (.inl ⟨q,X⟩) := by
    rw [baseRow,mulVec_add,Pi.add_apply]
    exact le_add_of_nonneg_right (nonneg_row S F H Q.nn _)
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
  linarith only [big,c1,c2,c3,c4,c5,pos]

/-- The supplementary purchases cost at most the unit price of each node and wall cell
times its volume bound, given unit prices for the cheapest columns at large walls. -/
theorem supply_cost (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) (la : Laminar y) (ord : Q.Ordered D)
    (unit : P × Finset (Cities n) → ℝ) (nn : ∀ k, 0 ≤ unit k)
    (price : ∀ r : Rows S, 0 < y (.inl r) → r.snd.val.wallSize = 1 →
      2 + Retention.eta z < cutSum (splitPoint x F.root) (outer H r \ inner H r) →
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
        exact mul_le_mul_of_nonneg_right (price r hy one large j off) pos.le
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

/-- The price of the corrected sweep, given unit prices for restorations by tail cell and
for supplementary columns by node and wall cell. -/
theorem sweep_price_bound (vir : D.Virtual) (lam : D.Nested)
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) (la : Laminar y)
    (v : C → ℝ) (nn : 0 ≤ v) (m : I → ℝ)
    (unit : Finset (Cities n) → ℝ) (unn : ∀ U, 0 ≤ unit U)
    (price : ∀ l, 0 < A.weight l → Diagram.costs F c (A.column l) ≤ unit (D.tail l.1))
    (wall : P × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wall k)
    (supply : ∀ r : Rows S, 0 < y (.inl r) → r.snd.val.wallSize = 1 →
      2 + Retention.eta z < cutSum (splitPoint x F.root) (outer H r \ inner H r) →
      Diagram.costs F c (A.least D ok r) ≤ wall (r.fst,outer H r \ inner H r)) :
    (A.sweep D ok y hx hz v nn).balance m ≤
      (Column.J:ℝ)*A.loss m + (∑ U ∈ Program.tails D, unit U * Program.volumeCap x F.root z U) +
        (∑ k ∈ wallKeys H S y, wall k * Program.volumeCap x F.root z k.2) +
        Diagram.costs F c ⬝ᵥ v := by
  have h := A.sweep_bound ok vir lam hx hz la v nn m unit unn price
  let Q := A.choose D ok z y v nn
  let _ := Q.order D
  have hs := Q.supply_cost D ok hx hz la (Q.by_order D) wall wnn (by
    intro r hy one large j hj
    rw [mem_singleton.mp hj]
    exact supply r hy one large)
  exact h.trans (by linarith only [hs])

end Reservations.Purchase.Offer.PrimaryFlow
