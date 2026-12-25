import Reservations.SpecialFromPool

/-!
# Wall certificates from the pool

A special wall of the paper's threshold diagram, with its split and its flexible directions, is
recorded as a `PoolWall`: the wall child `w = R.P` of the node `q`, a child-tree edge `s(a,b)` of
`R`, and `k` directions owned by `q` with designated head `w`, each flexible on the split
(`Flexible`: positive pool mass from both sides). From a family of such walls:

* `poolAux`, `poolSps`: the special-wall columns of all ordered pairs of directions at every wall
  (`pairSpecial`, built by `regionSpecial` from the arms `flexArm`);
* `poolSps_cost`: each column costs at most `J` times the sum of the prices of its two directions;
* `PoolWall.mass`, `PoolWall.opp`: the present mass of a direction (its pool volume) and its
  opposite cell;
* `PoolWall.toRuleOne`: a rule (i) certificate from the retention condition `M_f > 1 + e`;
* `PoolWall.toRuleThree`: a rule (iii) certificate from the retention conditions (no witness,
  `M_f ≥ e`) with base price `2Js⁺` and excesses `J(s_j − s⁺)`;
* `PoolWall.toRuleTwo`: a rule (ii) certificate from the retention condition (directions on both
  sides of every admissible test), at price `2Js⁺` for directions at the parent's price.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 4000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
  (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
  (root : Fin n)

/-- A special wall of the paper's threshold diagram with its split and flexible directions. -/
structure PoolWall where
  q : (Ret d hn keep htop hsingle).Node
  w : (Ret d hn keep htop hsingle).Child q
  R : d.Region
  hw : w.val.val = R.P
  a : Fin R.children.card
  b : Fin R.children.card
  hab : s(a,b) ∈ C.tree R
  hne : a ≠ b
  k : ℕ
  dir : Fin k → Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card))
  owner : ∀ j, ((paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
    (dir j).1).owner = q
  head : ∀ j, ((paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
    (dir j).1).head (dir j).2 = w.val
  flex : ∀ j, Flexible hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root
    (dir j) R a b

variable {hn C L hc hK hT root}

/-- The special-wall column joining directions `j` and `l` of a wall. -/
def PoolWall.pairSpecial (P : PoolWall hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK
    hT root) (j l : Fin P.k) :
    Special (paperDiag hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hn2 hT root) :=
  regionSpecial hn root (fullLabels d C (T := T))
    (paperHeads_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root) hn2 hT hc
    P.q P.w P.R P.hw P.a P.b P.hab P.hne (fun β => cond β (P.dir l) (P.dir j))
    (fun β => by cases β <;> exact P.owner _) (fun β => by cases β <;> exact P.head _)
    (fun β v => cond β (flexArm hn C L hc hK hn2 hT root (P.flex l) v)
      (flexArm hn C L hc hK hn2 hT root (P.flex j) v))
    (fun β v => by
      cases β
      · exact (flexArm_spec hn C L hc hK hn2 hT root (P.flex j) v).1
      · exact (flexArm_spec hn C L hc hK hn2 hT root (P.flex l) v).1)
    (fun β v => by
      cases β
      · exact (flexArm_spec hn C L hc hK hn2 hT root (P.flex j) v).2.1
      · exact (flexArm_spec hn C L hc hK hn2 hT root (P.flex l) v).2.1)

/-- The column index type of a family of walls: a wall and an ordered pair of its directions. -/
abbrev poolAux {m : ℕ} (walls : Fin m → PoolWall hn (keep := keep) (htop := htop)
    (hsingle := hsingle) C L hc hK hT root) := Σ t : Fin m, Fin (walls t).k × Fin (walls t).k

/-- The special-wall columns of a family of walls. -/
def poolSps {m : ℕ} (walls : Fin m → PoolWall hn (keep := keep) (htop := htop)
    (hsingle := hsingle) C L hc hK hT root) (a : poolAux walls) :
    Special (paperDiag hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hn2 hT root) :=
  (walls a.1).pairSpecial hn2 a.2.1 a.2.2

/-- Each special-wall column costs at most `J` times the sum of the prices of its directions. -/
theorem poolSps_cost {m : ℕ} (walls : Fin m → PoolWall hn (keep := keep) (htop := htop)
    (hsingle := hsingle) C L hc hK hT root) (a : poolAux walls) :
    Diagram.costs ((paperOffer hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
      root).withAux fun a => (poolSps hn2 walls a).col c) c (.inr a) ≤
      (Column.J:ℝ) * (((C.fullPrescription T).links L hc hK).s ((walls a.1).dir a.2.1).1 +
        ((C.fullPrescription T).links L hc hK).s ((walls a.1).dir a.2.2).1) :=
  Special.col_cost_le (poolSps hn2 walls) c a ((C.fullPrescription T).links L hc hK).s
    (fun β v => by
      cases β
      · exact (flexArm_spec hn C L hc hK hn2 hT root ((walls a.1).flex a.2.1) v).2.2
      · exact (flexArm_spec hn C L hc hK hn2 hT root ((walls a.1).flex a.2.2) v).2.2)

/-- The present mass of a direction at its wall: its pool volume. -/
def PoolWall.mass (P : PoolWall hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK
    hT root) (j : Fin P.k) : ℝ :=
  ∑ h, ∑ t, (paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
    root).a (P.dir j) h t

/-- The opposite cell of a direction. -/
def PoolWall.opp (P : PoolWall hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK
    hT root) (j : Fin P.k) : Finset (Cities n) :=
  Family.lift (((paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
    (P.dir j).1).side (!(P.dir j).2))

theorem PoolWall.mass_nonneg (P : PoolWall hn (keep := keep) (htop := htop) (hsingle := hsingle) C L
    hc hK hT root) (j : Fin P.k) : 0 ≤ P.mass j :=
  sum_nonneg fun h _ => sum_nonneg fun t _ => (paperPool hn (keep := keep) (htop := htop)
    (hsingle := hsingle) C L hc hK hT root).nn _ h t

theorem PoolWall.opp_nonempty (P : PoolWall hn (keep := keep) (htop := htop) (hsingle := hsingle) C L
    hc hK hT root) (j : Fin P.k) : (P.opp j).Nonempty := by
  obtain ⟨u,hu⟩ := (Ret d hn keep htop hsingle).ne _ (((paperHeads hn (keep := keep) (htop := htop)
    (hsingle := hsingle) C L hc hK hT root) (P.dir j).1).head (!(P.dir j).2)).2
  exact ⟨u.castSucc,Family.mem_lift.mpr ⟨u,((paperHeads hn (keep := keep) (htop := htop)
    (hsingle := hsingle) C L hc hK hT root) (P.dir j).1).inside _ hu,rfl⟩⟩

/-- **A rule (i) certificate from the pool**: the retention condition `M_f > 1 + e` (pool mass of the
flexible directions above `cut − 1`), with any price bounding `J(s_j + s_l)`. -/
def PoolWall.toRuleOne {m : ℕ} (walls : Fin m → PoolWall hn (keep := keep) (htop := htop)
    (hsingle := hsingle) C L hc hK hT root) (t : Fin m)
    (hlast : Fin.last n ∉ (Ret d hn keep htop hsingle).cells.node
      ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w))
    (dinj : Function.Injective (walls t).dir)
    (big : cutSum (splitPoint x root) ((Ret d hn keep htop hsingle).cells.node
      ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w)) - 1 < ∑ j, (walls t).mass j)
    (price : ℝ) (hprice : ∀ j l, j ≠ l → (Column.J:ℝ) *
      (((C.fullPrescription T).links L hc hK).s ((walls t).dir j).1 +
        ((C.fullPrescription T).links L hc hK).s ((walls t).dir l).1) ≤ price) :
    RuleOne (paperDiag hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hn2 hT root)
      (paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
      (poolSps hn2 walls) where
  q := (walls t).q
  w := (walls t).w
  hlast := hlast
  k := (walls t).k
  dir := (walls t).dir
  dinj := dinj
  owner := (walls t).owner
  head j := ((walls t).head j).symm
  A := (walls t).opp
  hA _ := rfl
  big := big
  ax j l := ⟨t,(j,l)⟩
  hax _ _ _ := ⟨rfl,rfl,rfl⟩
  price := price
  cost j l hjl := (poolSps_cost hn2 walls ⟨t,(j,l)⟩).trans (hprice j l hjl)

/-- **A rule (iii) certificate from the pool**: the retention conditions (no witness for every
admissible test and `cut − 2 ≤ M_f`) with the masses of the pool, base price `2Js⁺` and excesses
`J(s_j − s⁺)` for directions of price at least `s⁺`. -/
def PoolWall.toRuleThree {m : ℕ} (walls : Fin m → PoolWall hn (keep := keep) (htop := htop)
    (hsingle := hsingle) C L hc hK hT root) (t : Fin m)
    (hlast : Fin.last n ∉ (Ret d hn keep htop hsingle).cells.node
      ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w))
    (hD : cutSum (splitPoint x root) ((Ret d hn keep htop hsingle).cells.node
      ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w)) ≤ 3)
    (hD2 : 2 ≤ cutSum (splitPoint x root) ((Ret d hn keep htop hsingle).cells.node
      ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w)))
    (sP : ℝ) (hsP0 : 0 ≤ sP)
    (hsP : ∀ j, sP ≤ ((C.fullPrescription T).links L hc hK).s ((walls t).dir j).1)
    (nowit : ∀ X : ↥(paperTests hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hn2 hT
        root (walls t).q), X.val.outside = insert (walls t).w X.val.inside →
      Admissible.Side (splitPoint x root) ((Ret d hn keep htop hsingle).cells.node
          ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w)) (Fin.last n)
        ((Ret d hn keep htop hsingle).cells.expand X.val.inside) →
      Admissible.missing (splitPoint x root) ((Ret d hn keep htop hsingle).cells.node
          ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w))
          ((Ret d hn keep htop hsingle).cells.expand X.val.inside) ≤
        ∑ j ∈ univ.filter (fun j => (walls t).opp j ⊆
          (Ret d hn keep htop hsingle).cells.expand X.val.inside), (walls t).mass j ∧
      ((cutSum (splitPoint x root) ((Ret d hn keep htop hsingle).cells.node
          ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w)) - 2) -
          (cutSum (splitPoint x root) ((Ret d hn keep htop hsingle).cells.expand X.val.inside) - 2)) / 2
        ≤ ∑ j ∈ univ.filter (fun j => (walls t).opp j ⊆ ((Ret d hn keep htop hsingle).cells.node
          ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w) ∪
          (Ret d hn keep htop hsingle).cells.expand X.val.inside)ᶜ), (walls t).mass j)
    (big : cutSum (splitPoint x root) ((Ret d hn keep htop hsingle).cells.node
      ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w)) - 2 ≤ ∑ j, (walls t).mass j) :
    RuleThreeWall (paperDiag hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hn2 hT root)
      (paperTests hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hn2 hT root)
      (poolSps hn2 walls) x c where
  q := (walls t).q
  w := (walls t).w
  hlast := hlast
  hD := hD
  hD2 := hD2
  k := (walls t).k
  dir := (walls t).dir
  owner := (walls t).owner
  head j := ((walls t).head j).symm
  A := (walls t).opp
  hA _ := rfl
  Ane := (walls t).opp_nonempty
  mass := (walls t).mass
  mnn := (walls t).mass_nonneg
  nowit X hX hS := nowit X (by convert hX) hS
  big := big
  ax j l := ⟨t,(j,l)⟩
  hax _ _ _ := ⟨rfl,rfl,rfl⟩
  base := 2 * (Column.J:ℝ) * sP
  ex j := (Column.J:ℝ) * (((C.fullPrescription T).links L hc hK).s ((walls t).dir j).1 - sP)
  hb := mul_nonneg (mul_nonneg (by norm_num) J_nonneg) hsP0
  hex j := mul_nonneg J_nonneg (sub_nonneg.mpr (hsP j))
  hw j l _ := by
    have h := poolSps_cost hn2 walls ⟨t,(j,l)⟩
    simp only at h
    linarith

/-- **A rule (ii) certificate from the pool**: the retention condition (for every admissible test
of the wall, a flexible direction with opposite cell inside and one with opposite cell outside),
with any price bounding `J(s_j + s_l)`, for instance `2Js⁺` for directions at the parent's price. -/
def PoolWall.toRuleTwo {m : ℕ} (walls : Fin m → PoolWall hn (keep := keep) (htop := htop)
    (hsingle := hsingle) C L hc hK hT root) (t : Fin m)
    (sides : ∀ X : ↥(paperTests hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hn2 hT
        root (walls t).q), X.val.outside = insert (walls t).w X.val.inside →
      Admissible.Side (splitPoint x root) ((Ret d hn keep htop hsingle).cells.node
          ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w)) (Fin.last n)
        ((Ret d hn keep htop hsingle).cells.expand X.val.inside) →
      ∃ j l, j ≠ l ∧ (walls t).opp j ⊆ (Ret d hn keep htop hsingle).cells.expand X.val.inside ∧
        (walls t).opp l ⊆ ((Ret d hn keep htop hsingle).cells.node
          ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w) ∪
          (Ret d hn keep htop hsingle).cells.expand X.val.inside)ᶜ)
    (price : ℝ) (hprice : ∀ j l, j ≠ l → (Column.J:ℝ) *
      (((C.fullPrescription T).links L hc hK).s ((walls t).dir j).1 +
        ((C.fullPrescription T).links L hc hK).s ((walls t).dir l).1) ≤ price) :
    RuleTwo (paperDiag hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hn2 hT root)
      (paperTests hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hn2 hT root)
      (poolSps hn2 walls) x c where
  q := (walls t).q
  w := (walls t).w
  price := price
  pairs X hX hS := by
    obtain ⟨j,l,hjl,hj,hl⟩ := sides X (by convert hX) hS
    have hout := expand_insert_wall (H := (Ret d hn keep htop hsingle).cells) hX
    refine ⟨⟨t,(j,l)⟩,rfl,fun u hu => hj hu,fun u hu hmem => ?_,
      (poolSps_cost hn2 walls ⟨t,(j,l)⟩).trans (hprice j l hjl)⟩
    rw [hout,union_comm] at hmem
    exact (mem_compl.mp (hl hu)) hmem

end Reservations.Laminar
