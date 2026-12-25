import Reservations.SpecialPoolHeads
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# `OnFlows` from one family of pool walls

All the special-wall certificates of rules (i), (ii) and (iii) are built from one family of pool
walls (`PoolWallWith`), so that they share the columns `poolSpsWith`.

* `PoolWallWith.budget3`, `PoolWallWith.toRuleThree_budget`: the rule (iii) budget of a pool wall,
  `2Js⁺·(e/2) + ∑ J(s_j − s⁺)·M_j`;
* `poolCoverFlows`: `OnFlows` for any heads and any pool with cheap positive labels, from one family
  of pool walls, its split into rule (i), (ii) and (iii) walls with their retention conditions, and
  a cover of the special walls;
* `procPoolFlows`: the same on the retention of the downward process (`procKeep`), with the chain
  heads and the chain pool, from a table dominating the need `headNeedOf`.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 4000000

section Budget
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable {hn : 0 < n} {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
  {C : ChildTrees d} {hx : x ∈ subtourLP n} {L : d.Schedules hx} {hc : IsMetric c}
  {K₀ : Finset (Label n)} {hK : IsKruskal (-c) K₀} {root : Fin n}
  {heads : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn keep htop hsingle)}
  {A : PrimaryFlow (offer root heads (fullLabels d C (T := T))) x c
    ((C.fullPrescription T).links L hc hK).s}

/-- The rule (iii) budget of a pool wall with base price `s⁺`: `2Js⁺·(e/2) + ∑ J(s_j − s⁺)·M_j`. -/
def PoolWallWith.budget3 (P : PoolWallWith hn C L hc hK root A) (sP : ℝ) : ℝ :=
  2 * (Column.J:ℝ) * sP * ((cutSum (splitPoint x root) (Family.lift P.w.val.val) - 2) / 2) +
    ∑ j, (Column.J:ℝ) * (((C.fullPrescription T).links L hc hK).s (P.dir j).1 - sP) * P.mass j

theorem PoolWallWith.budget3_nonneg (P : PoolWallWith hn C L hc hK root A) {sP : ℝ}
    (hsP0 : 0 ≤ sP) (hsP : ∀ j, sP ≤ ((C.fullPrescription T).links L hc hK).s (P.dir j).1)
    (hD2 : 2 ≤ cutSum (splitPoint x root) (Family.lift P.w.val.val)) : 0 ≤ P.budget3 sP := by
  unfold PoolWallWith.budget3
  have hJ : (0:ℝ) ≤ Column.J := J_nonneg
  refine add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hJ) hsP0) (by linarith))
    (sum_nonneg fun j _ => mul_nonneg (mul_nonneg hJ (sub_nonneg.mpr (hsP j))) (P.mass_nonneg j))

end Budget

section Generic
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
  (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
  (root : Fin n)
  {heads : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn keep htop hsingle)}

/-- The budget of the rule (iii) certificate of a pool wall is `budget3`. -/
theorem PoolWallWith.toRuleThree_budget (hs : HeadSpec hn C heads)
    {A : PrimaryFlow (offer root heads (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s}
    (cheap : ∀ l, 0 < A.weight l → Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
      (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1)
    {m : ℕ} (walls : Fin m → PoolWallWith hn C L hc hK root A) (t : Fin m) (hlast hD hD2)
    (sP : ℝ) (hsP0 hsP nowit big) :
    (PoolWallWith.toRuleThree hn2 hT hs cheap walls t hlast hD hD2 sP hsP0 hsP nowit big).budget =
      (walls t).budget3 sP := rfl

/-- **`OnFlows` from one family of pool walls, for any heads.** The family `walls` is split by
`e1`, `e2`, `e3` into walls certified by rules (i), (ii) and (iii), each with the retention
conditions of its rule on the pool masses; every special wall of `W` is one of them, with the
rule (i) and (ii) prices bounded by the wall price. The columns are `poolSpsWith`. -/
theorem poolCoverFlows (hs : HeadSpec hn C heads)
    (A : PrimaryFlow (offer root heads (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s)
    (cheap : ∀ l, 0 < A.weight l → Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
      (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1)
    {m : ℕ} (walls : Fin m → PoolWallWith hn C L hc hK root A)
    {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (wall : (Ret d hn keep htop hsingle).Node × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wall k)
    (W : Finset (Finset (Fin n)))
    (small : ∀ q (w : (Ret d hn keep htop hsingle).Child q),
      cutSum (splitPoint x root) (Family.lift w.val.val) ≤ 2 + Retention.eta z ∨ w.val.val ∈ W)
    {m₁ m₂ m₃ : ℕ}
    -- rule (i) walls: `M_f > cut − 1`
    (e1 : Fin m₁ → Fin m) (dinj1 : ∀ i, Function.Injective (walls (e1 i)).dir)
    (big1 : ∀ i, cutSum (splitPoint x root) (Family.lift (walls (e1 i)).w.val.val) - 1 <
      ∑ j, (walls (e1 i)).mass j)
    (price1 : Fin m₁ → ℝ) (hprice1 : ∀ i j l, j ≠ l → (Column.J:ℝ) *
      (((C.fullPrescription T).links L hc hK).s ((walls (e1 i)).dir j).1 +
        ((C.fullPrescription T).links L hc hK).s ((walls (e1 i)).dir l).1) ≤ price1 i)
    -- rule (ii) walls: a direction inside and one outside every admissible test
    (e2 : Fin m₂ → Fin m)
    (sides2 : ∀ i (X : ↥(headTests hn C hc hn2 hT root hs (walls (e2 i)).q)),
      X.val.outside = insert (walls (e2 i)).w X.val.inside →
      Admissible.Side (splitPoint x root) (Family.lift (walls (e2 i)).w.val.val) (Fin.last n)
        ((Ret d hn keep htop hsingle).cells.expand X.val.inside) →
      ∃ j l, j ≠ l ∧ (walls (e2 i)).opp j ⊆ (Ret d hn keep htop hsingle).cells.expand X.val.inside ∧
        (walls (e2 i)).opp l ⊆ (Family.lift (walls (e2 i)).w.val.val ∪
          (Ret d hn keep htop hsingle).cells.expand X.val.inside)ᶜ)
    (price2 : Fin m₂ → ℝ) (hprice2 : ∀ i j l, j ≠ l → (Column.J:ℝ) *
      (((C.fullPrescription T).links L hc hK).s ((walls (e2 i)).dir j).1 +
        ((C.fullPrescription T).links L hc hK).s ((walls (e2 i)).dir l).1) ≤ price2 i)
    -- rule (iii) walls: no witness, `cut − 2 ≤ M_f`, base price `s⁺`
    (e3 : Fin m₃ → Fin m)
    (hD3 : ∀ i, cutSum (splitPoint x root) (Family.lift (walls (e3 i)).w.val.val) ≤ 3)
    (hD23 : ∀ i, 2 ≤ cutSum (splitPoint x root) (Family.lift (walls (e3 i)).w.val.val))
    (sP : Fin m₃ → ℝ) (hsP0 : ∀ i, 0 ≤ sP i)
    (hsP : ∀ i j, sP i ≤ ((C.fullPrescription T).links L hc hK).s ((walls (e3 i)).dir j).1)
    (nowit3 : ∀ i (X : ↥(headTests hn C hc hn2 hT root hs (walls (e3 i)).q)),
      X.val.outside = insert (walls (e3 i)).w X.val.inside →
      Admissible.Side (splitPoint x root) (Family.lift (walls (e3 i)).w.val.val) (Fin.last n)
        ((Ret d hn keep htop hsingle).cells.expand X.val.inside) →
      Admissible.missing (splitPoint x root) (Family.lift (walls (e3 i)).w.val.val)
          ((Ret d hn keep htop hsingle).cells.expand X.val.inside) ≤
        ∑ j ∈ univ.filter (fun j => (walls (e3 i)).opp j ⊆
          (Ret d hn keep htop hsingle).cells.expand X.val.inside), (walls (e3 i)).mass j ∧
      ((cutSum (splitPoint x root) (Family.lift (walls (e3 i)).w.val.val) - 2) -
          (cutSum (splitPoint x root) ((Ret d hn keep htop hsingle).cells.expand X.val.inside) - 2))
          / 2 ≤
        ∑ j ∈ univ.filter (fun j => (walls (e3 i)).opp j ⊆ (Family.lift (walls (e3 i)).w.val.val ∪
          (Ret d hn keep htop hsingle).cells.expand X.val.inside)ᶜ), (walls (e3 i)).mass j)
    (big3 : ∀ i, cutSum (splitPoint x root) (Family.lift (walls (e3 i)).w.val.val) - 2 ≤
      ∑ j, (walls (e3 i)).mass j)
    (cover : ∀ D ∈ W,
      (∃ i, (walls (e1 i)).w.val.val = D ∧ price1 i ≤ wall ((walls (e1 i)).q,Family.lift D)) ∨
      (∃ i, (walls (e2 i)).w.val.val = D ∧ price2 i ≤ wall ((walls (e2 i)).q,Family.lift D)) ∨
      (∃ i, (walls (e3 i)).w.val.val = D))
    (est : ((headDiag hn C hc hn2 hT root hs).withAux (offer root heads (fullLabels d C (T := T)))
      (fun a => (poolSpsWith hn2 hT hs cheap walls a).col c)).ProjAt c)
    (final : (Column.J:ℝ) * A.loss ((C.fullPrescription T).links L hc hK).ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails (headDiag hn C hc hn2 hT root hs),
        tailUnitPos (headDiag hn C hc hn2 hT root hs) A U *
          PrimaryFlow.Program.volumeCap x root z U) +
      (∑ k ∈ allWallKeys (Ret d hn keep htop hsingle).cells (headTests hn C hc hn2 hT root hs),
        wall k * PrimaryFlow.Program.volumeCap x root z k.2) +
      ∑ i, (walls (e3 i)).budget3 (sP i) ≤ (Column.J:ℝ) * tab.value z) :
    OnFlows ((C.fullPrescription T).links L hc hK) tab z :=
  headsCoverFlows hn C L hc hK hn2 hT root hs A cheap hz (poolSpsWith hn2 hT hs cheap walls)
    wall wnn W small
    (fun i => PoolWallWith.toRuleOne hn2 hT hs cheap walls (e1 i) (Family.last_not _) (dinj1 i)
      (big1 i) (price1 i) (hprice1 i))
    (fun i => PoolWallWith.toRuleTwo hn2 hT hs cheap walls (e2 i) (sides2 i) (price2 i)
      (hprice2 i))
    (fun i => PoolWallWith.toRuleThree hn2 hT hs cheap walls (e3 i) (Family.last_not _) (hD3 i)
      (hD23 i) (sP i) (hsP0 i) (hsP i) (nowit3 i) (big3 i))
    cover est final

end Generic

section Process
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (hn2 : 2 ≤ n)
  (hT : IsKruskal (-c) T) (root : Fin n) (R₀ : RetRule n) (z : ℝ)

/-- The chain heads on the retention of the downward process at threshold `z`. -/
abbrev procChainHeads :
    Fin (Fintype.card C.Edge + (zeroEdges c T).card) →
      Heads (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
        (procKeep_single x root R₀ z)) :=
  chainHeads hn (keep := procKeep x root R₀ z) (htop := procKeep_top x root R₀ z)
    (hsingle := procKeep_single x root R₀ z) C (portionAt (T := T) C L hc hK) hT root

theorem procChainSpec : HeadSpec hn C (procChainHeads hn C L hc hK hT root R₀ z) :=
  chainHeads_spec hn (keep := procKeep x root R₀ z) (htop := procKeep_top x root R₀ z)
    (hsingle := procKeep_single x root R₀ z) C (portionAt (T := T) C L hc hK) hT root

/-- The chain pool on the retention of the downward process at threshold `z`. -/
abbrev procChainPool :
    PrimaryFlow (offer root (procChainHeads hn C L hc hK hT root R₀ z) (fullLabels d C (T := T)))
      x c ((C.fullPrescription T).links L hc hK).s :=
  chainPoolAt hn (keep := procKeep x root R₀ z) (htop := procKeep_top x root R₀ z)
    (hsingle := procKeep_single x root R₀ z) C L hc hK hT root

theorem procChainPool_cheap :
    ∀ l, 0 < (procChainPool hn C L hc hK hT root R₀ z).weight l →
      Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
        (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1 :=
  chainPool_cheap hn (keep := procKeep x root R₀ z) (htop := procKeep_top x root R₀ z)
    (hsingle := procKeep_single x root R₀ z) C (portionAt (T := T) C L hc hK) L hc hK hT root
    _ _ _ _

/-- **Purchases with special walls on the process retention, from one family of pool walls of
the chain pool.** At a threshold `z ∈ (0,1)` with a table dominating the need, `OnFlows` holds
given a family of pool walls of the chain pool (whose masses are the present masses), its split
into rule (i), (ii) and (iii) walls with their retention conditions, a cover of the special walls
of the process with the rule (i) and (ii) prices bounded by the wall prices, the rule (iii)
budgets bounded by `budgetOf`, and the signed input. -/
theorem procPoolFlows
    (wallOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      (Ret d hn K htop hsingle).Node × Finset (Cities n) → ℝ)
    (wnn : ∀ K a b k, 0 ≤ wallOf K a b k)
    (budgetOf : ∀ K : Finset (Fin n) → Prop, K univ → (∀ v, K {v}) → ℝ)
    {tab : Retention.Table} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hdom : headNeedOf hn C L hc hK hn2 hT root
      (fun K a b => chainHeads hn (keep := K) (htop := a) (hsingle := b) C
        (portionAt (T := T) C L hc hK) hT root)
      (fun K a b => chainHeads_spec hn (keep := K) (htop := a) (hsingle := b) C
        (portionAt (T := T) C L hc hK) hT root)
      (fun K a b => chainPoolAt hn (keep := K) (htop := a) (hsingle := b) C L hc hK hT root)
      wallOf budgetOf
      (procKeep x root R₀ z) (procKeep_top x root R₀ z) (procKeep_single x root R₀ z) z ≤
        tab.value z)
    {m : ℕ} (walls : Fin m → PoolWallWith hn C L hc hK root (procChainPool hn C L hc hK hT root R₀ z))
    {m₁ m₂ m₃ : ℕ}
    (e1 : Fin m₁ → Fin m) (dinj1 : ∀ i, Function.Injective (walls (e1 i)).dir)
    (big1 : ∀ i, cutSum (splitPoint x root) (Family.lift (walls (e1 i)).w.val.val) - 1 <
      ∑ j, (walls (e1 i)).mass j)
    (price1 : Fin m₁ → ℝ) (hprice1 : ∀ i j l, j ≠ l → (Column.J:ℝ) *
      (((C.fullPrescription T).links L hc hK).s ((walls (e1 i)).dir j).1 +
        ((C.fullPrescription T).links L hc hK).s ((walls (e1 i)).dir l).1) ≤ price1 i)
    (e2 : Fin m₂ → Fin m)
    (sides2 : ∀ i (X : ↥(headTests hn C hc hn2 hT root (procChainSpec hn C L hc hK hT root R₀ z)
        (walls (e2 i)).q)),
      X.val.outside = insert (walls (e2 i)).w X.val.inside →
      Admissible.Side (splitPoint x root) (Family.lift (walls (e2 i)).w.val.val) (Fin.last n)
        ((Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
          (procKeep_single x root R₀ z)).cells.expand X.val.inside) →
      ∃ j l, j ≠ l ∧ (walls (e2 i)).opp j ⊆ (Ret d hn (procKeep x root R₀ z)
          (procKeep_top x root R₀ z) (procKeep_single x root R₀ z)).cells.expand X.val.inside ∧
        (walls (e2 i)).opp l ⊆ (Family.lift (walls (e2 i)).w.val.val ∪
          (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
            (procKeep_single x root R₀ z)).cells.expand X.val.inside)ᶜ)
    (price2 : Fin m₂ → ℝ) (hprice2 : ∀ i j l, j ≠ l → (Column.J:ℝ) *
      (((C.fullPrescription T).links L hc hK).s ((walls (e2 i)).dir j).1 +
        ((C.fullPrescription T).links L hc hK).s ((walls (e2 i)).dir l).1) ≤ price2 i)
    (e3 : Fin m₃ → Fin m)
    (hD3 : ∀ i, cutSum (splitPoint x root) (Family.lift (walls (e3 i)).w.val.val) ≤ 3)
    (hD23 : ∀ i, 2 ≤ cutSum (splitPoint x root) (Family.lift (walls (e3 i)).w.val.val))
    (sP : Fin m₃ → ℝ) (hsP0 : ∀ i, 0 ≤ sP i)
    (hsP : ∀ i j, sP i ≤ ((C.fullPrescription T).links L hc hK).s ((walls (e3 i)).dir j).1)
    (nowit3 : ∀ i (X : ↥(headTests hn C hc hn2 hT root (procChainSpec hn C L hc hK hT root R₀ z)
        (walls (e3 i)).q)),
      X.val.outside = insert (walls (e3 i)).w X.val.inside →
      Admissible.Side (splitPoint x root) (Family.lift (walls (e3 i)).w.val.val) (Fin.last n)
        ((Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
          (procKeep_single x root R₀ z)).cells.expand X.val.inside) →
      Admissible.missing (splitPoint x root) (Family.lift (walls (e3 i)).w.val.val)
          ((Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
            (procKeep_single x root R₀ z)).cells.expand X.val.inside) ≤
        ∑ j ∈ univ.filter (fun j => (walls (e3 i)).opp j ⊆
          (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
            (procKeep_single x root R₀ z)).cells.expand X.val.inside), (walls (e3 i)).mass j ∧
      ((cutSum (splitPoint x root) (Family.lift (walls (e3 i)).w.val.val) - 2) -
          (cutSum (splitPoint x root) ((Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
            (procKeep_single x root R₀ z)).cells.expand X.val.inside) - 2)) / 2 ≤
        ∑ j ∈ univ.filter (fun j => (walls (e3 i)).opp j ⊆ (Family.lift (walls (e3 i)).w.val.val ∪
          (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
            (procKeep_single x root R₀ z)).cells.expand X.val.inside)ᶜ), (walls (e3 i)).mass j)
    (big3 : ∀ i, cutSum (splitPoint x root) (Family.lift (walls (e3 i)).w.val.val) - 2 ≤
      ∑ j, (walls (e3 i)).mass j)
    (cover : ∀ D ∈ procWalls x root R₀ z,
      (∃ i, (walls (e1 i)).w.val.val = D ∧ price1 i ≤ wallOf (procKeep x root R₀ z)
        (procKeep_top x root R₀ z) (procKeep_single x root R₀ z) ((walls (e1 i)).q,Family.lift D)) ∨
      (∃ i, (walls (e2 i)).w.val.val = D ∧ price2 i ≤ wallOf (procKeep x root R₀ z)
        (procKeep_top x root R₀ z) (procKeep_single x root R₀ z) ((walls (e2 i)).q,Family.lift D)) ∨
      (∃ i, (walls (e3 i)).w.val.val = D))
    (hbudget : ∑ i, (walls (e3 i)).budget3 (sP i) ≤
      budgetOf (procKeep x root R₀ z) (procKeep_top x root R₀ z) (procKeep_single x root R₀ z))
    (est : ((headDiag hn C hc hn2 hT root (procChainSpec hn C L hc hK hT root R₀ z)).withAux
      (offer root (procChainHeads hn C L hc hK hT root R₀ z) (fullLabels d C (T := T)))
      (fun a => (poolSpsWith hn2 hT (procChainSpec hn C L hc hK hT root R₀ z)
        (procChainPool_cheap hn C L hc hK hT root R₀ z) walls a).col c)).ProjAt c) :
    OnFlows ((C.fullPrescription T).links L hc hK) tab z :=
  procChainFlows hn C L hc hK hn2 hT root R₀ wallOf wnn budgetOf hz hdom
    (poolSpsWith hn2 hT (procChainSpec hn C L hc hK hT root R₀ z)
      (procChainPool_cheap hn C L hc hK hT root R₀ z) walls)
    (fun i => PoolWallWith.toRuleOne hn2 hT (procChainSpec hn C L hc hK hT root R₀ z)
      (procChainPool_cheap hn C L hc hK hT root R₀ z) walls (e1 i) (Family.last_not _) (dinj1 i)
      (big1 i) (price1 i) (hprice1 i))
    (fun i => PoolWallWith.toRuleTwo hn2 hT (procChainSpec hn C L hc hK hT root R₀ z)
      (procChainPool_cheap hn C L hc hK hT root R₀ z) walls (e2 i) (sides2 i) (price2 i)
      (hprice2 i))
    (fun i => PoolWallWith.toRuleThree hn2 hT (procChainSpec hn C L hc hK hT root R₀ z)
      (procChainPool_cheap hn C L hc hK hT root R₀ z) walls (e3 i) (Family.last_not _) (hD3 i)
      (hD23 i) (sP i) (hsP0 i) (hsP i) (nowit3 i) (big3 i))
    cover hbudget est

end Process

end Reservations.Laminar
