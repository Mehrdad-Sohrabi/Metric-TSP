import Reservations.SpecialRuleOne

/-!
# Rule (i) walls: from the retention condition to entering columns

* `outside_eq_insert`: a closed test with one wall child `w` has outer set `insert w` of its
  inner set.
* `RuleOne`: the data of a rule (i) special wall of a diagram: the wall child `w` of `q`, the
  flexible directions (owned by `q`, designated head `w`) with their opposite cells, pool mass
  above `cut(w) − 1` (the draft's `M_f > 1 + e`), and auxiliary columns for all ordered pairs of
  distinct directions, of price at most `price`.
* `RuleOne.cand`: every deficient row whose wall is the rule (i) wall has an entering auxiliary
  column of price at most `price`, using `deficient_side` and `rule_i_cand`.
-/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix Twins
open scoped Classical

/-- A closed test with one wall child `w` has outer set `insert w` of its inner set. -/
theorem outside_eq_insert {E : Type} [DecidableEq E] {X : Test E} (sub : X.inside ⊆ X.outside)
    (one : X.wallSize = 1) {w : E} (hw : w ∈ X.outside) (hwi : w ∉ X.inside) :
    X.outside = insert w X.inside := by
  have hc : (X.outside \ X.inside).card = 1 := by
    rw [card_sdiff_of_subset sub]
    unfold Test.wallSize at one
    exact one
  obtain ⟨a,ha⟩ := card_eq_one.mp hc
  have hwm : w ∈ X.outside \ X.inside := mem_sdiff.mpr ⟨hw,hwi⟩
  rw [ha,mem_singleton] at hwm
  subst hwm
  rw [← union_sdiff_of_subset sub,ha,union_comm]
  rfl

variable {n : ℕ} {I P C Aux : Type} [PartialOrder P] [Fintype P] [Fintype I] {V : P → Type}
  {H : Cells (Cities n) V} {F : Offer n I P C} {D : Diagram F H}

/-- **A rule (i) special wall** of the diagram `D` for the pool `pool` and the special walls `sps`:
the wall child `w` of `q`, `k` flexible directions owned by `q` with designated head `w`, their
opposite cells `A`, pool mass above `cut(w) − 1`, and auxiliary columns `ax j l` joining any two
distinct directions, of price at most `price`. -/
structure RuleOne (D : Diagram F H) {x c : Edge n → ℝ} {s : I → ℝ} (pool : PrimaryFlow F x c s)
    (sps : Aux → Special D) where
  q : P
  w : V q
  hlast : Fin.last n ∉ H.node (H.child q w)
  k : ℕ
  dir : Fin k → Dir I
  dinj : Function.Injective dir
  owner : ∀ j, F.owner (dir j).1 = q
  head : ∀ j, H.child q w = D.design (dir j).1 (dir j).2
  A : Fin k → Finset (Cities n)
  hA : ∀ j, (↑(A j) : Set (Cities n)) = D.region (dir j).1 (!(dir j).2)
  big : cutSum (splitPoint x F.root) (H.node (H.child q w)) - 1 <
    ∑ j, ∑ h, ∑ t, pool.a (dir j) h t
  ax : Fin k → Fin k → Aux
  hax : ∀ j l, j ≠ l → (sps (ax j l)).q = q ∧ (sps (ax j l)).dir false = dir j ∧
    (sps (ax j l)).dir true = dir l
  price : ℝ
  cost : ∀ j l, j ≠ l →
    Diagram.costs (F.withAux fun a => (sps a).col c) c (.inr (ax j l)) ≤ price

/-- **Entering columns at a rule (i) wall.** A deficient row whose wall is the rule (i) wall has
an entering auxiliary column of price at most the wall's price. -/
theorem RuleOne.cand [Fintype Aux] {x : Twins.Labels n} {c : Edge n → ℝ} {s : I → ℝ}
    {pool : PrimaryFlow F x c s} {sps : Aux → Special D} (W : RuleOne D pool sps)
    (hx : x ∈ subtourLP n) {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (vir : D.Virtual)
    {S : ∀ q, Finset (Test (V q))} (valid : ∀ q X, X ∈ S q → X.Valid (D.adj q)) (r : Rows S)
    (hq : r.fst = W.q)
    (hwall : outer H r \ inner H r = H.node (H.child W.q W.w)) (one : r.snd.val.wallSize = 1)
    (short : incoming x F.root (PrimaryFlow.factor z) (inner H r) (outer H r) < 1) :
    ∃ j, incidence S ((F.withAux fun a => (sps a).col c).arcs H)
        (F.withAux fun a => (sps a).col c).target (.inl r) j = 1 ∧
      Diagram.costs (F.withAux fun a => (sps a).col c) c j ≤ W.price := by
  obtain ⟨q',X⟩ := r
  change q' = W.q at hq
  subst hq
  have hv := valid _ X.val X.property
  -- the wall child of the row is `W.w`
  obtain ⟨u,hu⟩ := H.point (H.child _ W.w)
  rw [← hwall] at hu
  obtain ⟨huo,hui⟩ := mem_sdiff.mp hu
  have huw : H.locate _ u = some W.w := (H.found _ u W.w).mpr (by rw [← hwall]; exact mem_sdiff.mpr ⟨huo,hui⟩)
  obtain ⟨e,he,hue⟩ := H.expand_iff.mp huo
  rw [huw] at hue
  cases hue
  have hwi : W.w ∉ X.val.inside := fun h => hui (H.expand_iff.mpr ⟨W.w,h,huw⟩)
  have hwX : X.val.outside = insert W.w X.val.inside := outside_eq_insert hv.1.sub one he hwi
  have side := deficient_side hx hz valid X hwX one short
  exact rule_i_cand hx vir valid pool sps _ W.w W.hlast W.dir W.dinj W.owner W.head W.A W.hA W.big
    W.ax W.hax W.cost X hwX side

end Reservations.Purchase.Offer
