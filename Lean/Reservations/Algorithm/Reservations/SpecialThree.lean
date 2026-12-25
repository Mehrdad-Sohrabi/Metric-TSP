import Reservations.SpecialPaper

/-!
# Rule (ii) and rule (iii) wall certificates

* `RuleTwo`: a special wall retained by rule (ii): for every admissible test of the wall, a special
  wall column joins a direction whose opposite cell is inside to one whose opposite cell is outside
  (the draft's "some direction on each side has a common split"), of price at most `price`.
  `RuleTwo.cand`: every deficient row of the wall has an entering column of price at most `price`.
* `RuleThreeWall`: a special wall retained by rule (iii): the flexible directions, their masses,
  the retention conditions (no admissible witness, `M_f ≥ e`), the pole-path special-wall columns
  for all ordered pairs, and their prices. Its listed tests `Xs` are all tests of the wall with an
  admissible inner set. `RuleThreeWall.advance` is `rule_iii_special` for these tests.
* `rules_advance`: the advance vectors of finitely many rule (iii) walls add up (`advance_union`):
  one vector covers every admissible test of every rule (iii) wall, at cost at most the sum of the
  walls' budgets `base·(e/2) + ∑ ex·mass`.
-/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix Twins
open scoped Classical

variable {n : ℕ} {I P C Aux : Type} [PartialOrder P] [Fintype P] [Fintype I] {V : P → Type}
  {H : Cells (Cities n) V} {F : Offer n I P C} {D : Diagram F H}

/-- **A rule (ii) special wall.** For every admissible test of the wall `w` of `q`, a special-wall
column of price at most `price` has its first opposite cell inside and its second outside. -/
structure RuleTwo (D : Diagram F H) (S : ∀ q, Finset (Test (V q))) (sps : Aux → Special D)
    (x : Twins.Labels n) (c : Edge n → ℝ) where
  q : P
  w : V q
  price : ℝ
  pairs : ∀ X : ↥(S q), X.val.outside = insert w X.val.inside →
    Admissible.Side (splitPoint x F.root) (H.node (H.child q w)) (Fin.last n)
      (H.expand X.val.inside) →
    ∃ a, (sps a).q = q ∧
      (∀ u ∈ D.region ((sps a).dir false).1 (!((sps a).dir false).2), u ∈ H.expand X.val.inside) ∧
      (∀ u ∈ D.region ((sps a).dir true).1 (!((sps a).dir true).2), u ∉ H.expand X.val.outside) ∧
      Diagram.costs (F.withAux fun a => (sps a).col c) c (.inr a) ≤ price

/-- The wall child of a one-wall row whose outer-minus-inner cities are the cities of `w`. -/
theorem row_wall {S : ∀ q, Finset (Test (V q))} (valid : ∀ q X, X ∈ S q → X.Valid (D.adj q))
    {q : P} {w : V q} (X : ↥(S q)) (one : X.val.wallSize = 1)
    (hwall : H.expand X.val.outside \ H.expand X.val.inside = H.node (H.child q w)) :
    X.val.outside = insert w X.val.inside := by
  have hv := valid _ X.val X.property
  obtain ⟨u,hu⟩ := H.point (H.child q w)
  have hu' := hu
  rw [← hwall] at hu'
  obtain ⟨huo,hui⟩ := mem_sdiff.mp hu'
  have huw : H.locate q u = some w := (H.found q u w).mpr hu
  obtain ⟨e,he,hue⟩ := H.expand_iff.mp huo
  rw [huw] at hue
  cases hue
  have hwi : w ∉ X.val.inside := fun h => hui (H.expand_iff.mpr ⟨w,h,huw⟩)
  exact outside_eq_insert hv.1.sub one he hwi

/-- **Entering columns at a rule (ii) wall.** -/
theorem RuleTwo.cand [Fintype Aux] {x : Twins.Labels n} {c : Edge n → ℝ}
    {S : ∀ q, Finset (Test (V q))} {sps : Aux → Special D} (W : RuleTwo D S sps x c)
    (hx : x ∈ subtourLP n) {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (valid : ∀ q X, X ∈ S q → X.Valid (D.adj q)) (r : Rows S) (hq : r.fst = W.q)
    (hwall : outer H r \ inner H r = H.node (H.child W.q W.w)) (one : r.snd.val.wallSize = 1)
    (short : incoming x F.root (PrimaryFlow.factor z) (inner H r) (outer H r) < 1) :
    ∃ j, incidence S ((F.withAux fun a => (sps a).col c).arcs H)
        (F.withAux fun a => (sps a).col c).target (.inl r) j = 1 ∧
      Diagram.costs (F.withAux fun a => (sps a).col c) c j ≤ W.price := by
  obtain ⟨q',X⟩ := r
  change q' = W.q at hq
  subst hq
  have hwX := row_wall valid X one hwall
  obtain ⟨a,haq,hin,hout,hc⟩ := W.pairs X hwX (deficient_side hx hz valid X hwX one short)
  exact ⟨.inr a,Special.enters_family sps c a X haq.symm hin hout,hc⟩

/-- **A rule (iii) special wall.** The wall `w` of `q` with cut between 2 and 3, the flexible
directions with masses and opposite cells, the retention conditions of rule (iii) for every
admissible test (no witness) and `cut − 2 ≤ M_f`, special-wall columns `ax j l` for all ordered
pairs of distinct directions, and their prices `base + ex j + ex l`. -/
structure RuleThreeWall (D : Diagram F H) (S : ∀ q, Finset (Test (V q))) (sps : Aux → Special D)
    (x : Twins.Labels n) (c : Edge n → ℝ) where
  q : P
  w : V q
  hlast : Fin.last n ∉ H.node (H.child q w)
  hD : cutSum (splitPoint x F.root) (H.node (H.child q w)) ≤ 3
  hD2 : 2 ≤ cutSum (splitPoint x F.root) (H.node (H.child q w))
  k : ℕ
  dir : Fin k → Dir I
  owner : ∀ j, F.owner (dir j).1 = q
  head : ∀ j, H.child q w = D.design (dir j).1 (dir j).2
  A : Fin k → Finset (Cities n)
  hA : ∀ j, (↑(A j) : Set (Cities n)) = D.region (dir j).1 (!(dir j).2)
  Ane : ∀ j, (A j).Nonempty
  mass : Fin k → ℝ
  mnn : ∀ j, 0 ≤ mass j
  nowit : ∀ X : ↥(S q), X.val.outside = insert w X.val.inside →
    Admissible.Side (splitPoint x F.root) (H.node (H.child q w)) (Fin.last n)
      (H.expand X.val.inside) →
    Admissible.missing (splitPoint x F.root) (H.node (H.child q w)) (H.expand X.val.inside) ≤
        ∑ j ∈ univ.filter (fun j => A j ⊆ H.expand X.val.inside), mass j ∧
      ((cutSum (splitPoint x F.root) (H.node (H.child q w)) - 2) -
          (cutSum (splitPoint x F.root) (H.expand X.val.inside) - 2)) / 2 ≤
        ∑ j ∈ univ.filter (fun j => A j ⊆ (H.node (H.child q w) ∪ H.expand X.val.inside)ᶜ), mass j
  big : cutSum (splitPoint x F.root) (H.node (H.child q w)) - 2 ≤ ∑ j, mass j
  ax : Fin k → Fin k → Aux
  hax : ∀ j l, j ≠ l → (sps (ax j l)).q = q ∧ (sps (ax j l)).dir false = dir j ∧
    (sps (ax j l)).dir true = dir l
  base : ℝ
  ex : Fin k → ℝ
  hb : 0 ≤ base
  hex : ∀ j, 0 ≤ ex j
  hw : ∀ j l, j ≠ l →
    Diagram.costs (F.withAux fun a => (sps a).col c) c (.inr (ax j l)) ≤ base + ex j + ex l

namespace RuleThreeWall
variable {S : ∀ q, Finset (Test (V q))} {sps : Aux → Special D} {x : Twins.Labels n}
  {c : Edge n → ℝ}

/-- The tests of a rule (iii) wall with an admissible inner set. -/
def Xs (W : RuleThreeWall D S sps x c) : Finset ↥(S W.q) :=
  univ.filter fun X => X.val.outside = insert W.w X.val.inside ∧
    Admissible.Side (splitPoint x F.root) (H.node (H.child W.q W.w)) (Fin.last n)
      (H.expand X.val.inside)

/-- The budget of a rule (iii) wall: `base·(e/2) + ∑ ex·mass`. -/
def budget (W : RuleThreeWall D S sps x c) : ℝ :=
  W.base * ((cutSum (splitPoint x F.root) (H.node (H.child W.q W.w)) - 2) / 2) +
    ∑ j, W.ex j * W.mass j

/-- The rows covered at a rule (iii) wall. -/
def rows (W : RuleThreeWall D S sps x c) : Set (Rows S) :=
  {r | ∃ X ∈ W.Xs, r = ⟨W.q,X⟩}

/-- **The rule (iii) purchases at one wall.** -/
theorem advance [Fintype C] [Fintype Aux] (W : RuleThreeWall D S sps x c)
    (hx : x ∈ subtourLP n) {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (vir : D.Virtual)
    (valid : ∀ q X, X ∈ S q → X.Valid (D.adj q)) :
    ∃ v : C ⊕ Aux → ℝ, 0 ≤ v ∧
      (∀ r ∈ W.rows, 1 ≤ incoming x F.root (PrimaryFlow.factor z) (inner H r) (outer H r) +
        ∑ j, incidence S ((F.withAux fun a => (sps a).col c).arcs H)
          (F.withAux fun a => (sps a).col c).target (.inl r) j * v j) ∧
      ∑ j, Diagram.costs (F.withAux fun a => (sps a).col c) c j * v j ≤ W.budget := by
  obtain ⟨v,vnn,cover,costv⟩ := rule_iii_special hx F.root hz vir valid sps c W.q W.w W.hlast W.hD
    W.hD2 W.Xs (fun X hX => (mem_filter.mp hX).2.1) (fun X hX => (mem_filter.mp hX).2.2) W.dir
    W.owner W.head W.A W.hA W.Ane W.mass W.mnn
    (fun X hX => W.nowit X (mem_filter.mp hX).2.1 (mem_filter.mp hX).2.2) W.big W.ax W.hax W.base
    W.ex W.hb W.hex W.hw
  refine ⟨v,vnn,fun r hr => ?_,costv⟩
  obtain ⟨X,hX,rfl⟩ := hr
  exact cover X hX

/-- **A deficient row of a rule (iii) wall is covered.** -/
theorem mem_rows (W : RuleThreeWall D S sps x c) (hx : x ∈ subtourLP n) {z : ℝ}
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (valid : ∀ q X, X ∈ S q → X.Valid (D.adj q)) (r : Rows S)
    (hq : r.fst = W.q) (hwall : outer H r \ inner H r = H.node (H.child W.q W.w))
    (one : r.snd.val.wallSize = 1)
    (short : incoming x F.root (PrimaryFlow.factor z) (inner H r) (outer H r) < 1) :
    r ∈ W.rows := by
  obtain ⟨q',X⟩ := r
  change q' = W.q at hq
  subst hq
  have hwX := row_wall valid X one hwall
  exact ⟨X,mem_filter.mpr ⟨mem_univ _,hwX,deficient_side hx hz valid X hwX one short⟩,rfl⟩

end RuleThreeWall

/-- **The rule (iii) purchases at all rule (iii) walls.** One advance vector covers every
admissible test of every rule (iii) wall, at cost at most the sum of the walls' budgets. -/
theorem rules_advance [Fintype C] [Fintype Aux] {S : ∀ q, Finset (Test (V q))}
    {sps : Aux → Special D} {x : Twins.Labels n} {c : Edge n → ℝ} {m : ℕ}
    (walls : Fin m → RuleThreeWall D S sps x c) (hx : x ∈ subtourLP n) {z : ℝ}
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (vir : D.Virtual) (valid : ∀ q X, X ∈ S q → X.Valid (D.adj q)) :
    ∃ v : C ⊕ Aux → ℝ, 0 ≤ v ∧
      (∀ t, ∀ r ∈ (walls t).rows, 1 ≤ incoming x F.root (PrimaryFlow.factor z) (inner H r) (outer H r) +
        ∑ j, incidence S ((F.withAux fun a => (sps a).col c).arcs H)
          (F.withAux fun a => (sps a).col c).target (.inl r) j * v j) ∧
      ∑ j, Diagram.costs (F.withAux fun a => (sps a).col c) c j * v j ≤ ∑ t, (walls t).budget :=
  advance_union (fun r j => incidence S ((F.withAux fun a => (sps a).col c).arcs H)
      (F.withAux fun a => (sps a).col c).target (.inl r) j)
    (fun r j => incidence_nonneg S _ (.inl r) j) _ _ (fun t => (walls t).rows)
    (fun t => (walls t).budget) fun t => (walls t).advance hx hz vir valid

end Reservations.Purchase.Offer
