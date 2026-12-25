import Reservations.SpecialHeads
import Reservations.SpecialPoolWalls
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Wall certificates from the pool, for any heads

`SpecialFromPool` and `SpecialPoolWalls` build the special-wall columns and the rule (i), (ii),
(iii) certificates from the paper's pool `paperPool`. The constructions use only that the heads
satisfy `HeadSpec` and that the pool's positive labels are cheap. Here they are restated for any
heads and any pool with cheap positive labels, in particular the chain heads and the chain pool,
whose designated head is the draft's `A*` and whose volume in a direction is the mass surviving
the chain (`chain_vol_eq`), i.e. the draft's present mass.

* `FlexWith`, `flexWith_arm`, `flexArmWith`: flexible directions and their arms;
* `PoolWallWith`: a special wall with a split and flexible directions owned by its parent with
  head the wall; `poolSpsWith` the columns of all ordered pairs of directions, `poolSpsWith_cost`;
* `PoolWallWith.toRuleOne`, `.toRuleTwo`, `.toRuleThree`: the certificates from the retention
  conditions on the pool masses.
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
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (root : Fin n)
  {heads : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn keep htop hsingle)}

/-- A direction is flexible on the split of `R` at `s(a,b)` when the pool carries positive mass
from both sides of the split. -/
def FlexWith (A : PrimaryFlow (offer root heads (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s)
    (dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card))) (R : d.Region)
    (a b : Fin R.children.card) : Prop :=
  ∀ v : Bool, ∃ h t, 0 < A.a dd h t ∧ h ∈ Family.lift (regionSide C R (cond v b a) (cond v a b))

/-- **An arm of a flexible direction**: a label from side `v` of the split into the opposite side
of the direction's link, of cost at most `μ` times the link's price. -/
theorem flexWith_arm (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (hs : HeadSpec hn C heads)
    (A : PrimaryFlow (offer root heads (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s)
    (cheap : ∀ l, 0 < A.weight l → Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
      (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1)
    {dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card))} {R : d.Region}
    {a b : Fin R.children.card} (hf : FlexWith hn C L hc hK root A dd R a b) (v : Bool) :
    ∃ uv : Fin n × Fin n, uv.1 ∈ regionSide C R (cond v b a) (cond v a b) ∧
      uv.2 ∈ (heads dd.1).side (!dd.2) ∧
      c s(uv.1,uv.2) ≤ (Column.mu:ℝ) * ((C.fullPrescription T).links L hc hK).s dd.1 := by
  obtain ⟨h,t,pos,hh⟩ := hf v
  obtain ⟨-,ht⟩ := A.support (headDiag hn C hc hn2 hT root hs) pos.ne'
  obtain ⟨u,hu,rfl⟩ := Family.mem_lift.mp hh
  have ht' : t ∈ Family.lift ((heads dd.1).side (!dd.2)) := ht
  obtain ⟨t',ht'',rfl⟩ := Family.mem_lift.mp ht'
  refine ⟨(u,t'),hu,ht'',?_⟩
  -- the two ends are distinct: the label leaves the designated head for the opposite side
  have hne : u ≠ t' := by
    rintro rfl
    obtain ⟨hh1,-⟩ := A.support (headDiag hn C hc hn2 hT root hs) pos.ne'
    exact Set.disjoint_left.mp ((headDiag hn C hc hn2 hT root hs).sides dd.1 dd.2)
      ((headDiag hn C hc hn2 hT root hs).contained _ _ _ hh1) ht
  have ch := cheap (dd,(u.castSucc,t'.castSucc)) pos
  simp only at ch
  rw [twinCost_castSucc c root hne,J_eq,mul_assoc] at ch
  have hp : (0:ℝ) < Cover.p := by norm_num [Cover.p]
  exact le_of_mul_le_mul_left ch hp

/-- The arm of a flexible direction on side `v`. -/
def flexArmWith (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (hs : HeadSpec hn C heads)
    (A : PrimaryFlow (offer root heads (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s)
    (cheap : ∀ l, 0 < A.weight l → Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
      (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1)
    {dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card))} {R : d.Region}
    {a b : Fin R.children.card} (hf : FlexWith hn C L hc hK root A dd R a b) (v : Bool) :
    Fin n × Fin n :=
  (flexWith_arm hn C L hc hK root hn2 hT hs A cheap hf v).choose

theorem flexArmWith_spec (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (hs : HeadSpec hn C heads)
    (A : PrimaryFlow (offer root heads (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s)
    (cheap : ∀ l, 0 < A.weight l → Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
      (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1)
    {dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card))} {R : d.Region}
    {a b : Fin R.children.card} (hf : FlexWith hn C L hc hK root A dd R a b) (v : Bool) :
    (flexArmWith hn C L hc hK root hn2 hT hs A cheap hf v).1 ∈
        regionSide C R (cond v b a) (cond v a b) ∧
      (flexArmWith hn C L hc hK root hn2 hT hs A cheap hf v).2 ∈ (heads dd.1).side (!dd.2) ∧
      c s((flexArmWith hn C L hc hK root hn2 hT hs A cheap hf v).1,
          (flexArmWith hn C L hc hK root hn2 hT hs A cheap hf v).2) ≤
        (Column.mu:ℝ) * ((C.fullPrescription T).links L hc hK).s dd.1 :=
  (flexWith_arm hn C L hc hK root hn2 hT hs A cheap hf v).choose_spec

/-- A special wall of the threshold diagram of the heads, with its split and flexible directions
owned by the wall's parent with head the wall. -/
structure PoolWallWith (A : PrimaryFlow (offer root heads (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s) where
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
  owner : ∀ j, (heads (dir j).1).owner = q
  head : ∀ j, (heads (dir j).1).head (dir j).2 = w.val
  flex : ∀ j, FlexWith hn C L hc hK root A (dir j) R a b

variable {hn C L hc hK root}
variable (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (hs : HeadSpec hn C heads)
  {A : PrimaryFlow (offer root heads (fullLabels d C (T := T))) x c
    ((C.fullPrescription T).links L hc hK).s}
  (cheap : ∀ l, 0 < A.weight l → Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
    (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1)

/-- The special-wall column joining directions `j` and `l` of a wall. -/
def PoolWallWith.pairSpecial (P : PoolWallWith hn C L hc hK root A) (j l : Fin P.k) :
    Special (headDiag hn C hc hn2 hT root hs) :=
  regionSpecial hn root (fullLabels d C (T := T)) hs hn2 hT hc
    P.q P.w P.R P.hw P.a P.b P.hab P.hne (fun β => cond β (P.dir l) (P.dir j))
    (fun β => by cases β <;> exact P.owner _) (fun β => by cases β <;> exact P.head _)
    (fun β v => cond β (flexArmWith hn C L hc hK root hn2 hT hs A cheap (P.flex l) v)
      (flexArmWith hn C L hc hK root hn2 hT hs A cheap (P.flex j) v))
    (fun β v => by
      cases β
      · exact (flexArmWith_spec hn C L hc hK root hn2 hT hs A cheap (P.flex j) v).1
      · exact (flexArmWith_spec hn C L hc hK root hn2 hT hs A cheap (P.flex l) v).1)
    (fun β v => by
      cases β
      · exact (flexArmWith_spec hn C L hc hK root hn2 hT hs A cheap (P.flex j) v).2.1
      · exact (flexArmWith_spec hn C L hc hK root hn2 hT hs A cheap (P.flex l) v).2.1)

/-- The column index type of a family of walls. -/
abbrev poolAuxWith {m : ℕ} (walls : Fin m → PoolWallWith hn C L hc hK root A) :=
  Σ t : Fin m, Fin (walls t).k × Fin (walls t).k

/-- The special-wall columns of a family of walls. -/
def poolSpsWith {m : ℕ} (walls : Fin m → PoolWallWith hn C L hc hK root A)
    (a : poolAuxWith walls) : Special (headDiag hn C hc hn2 hT root hs) :=
  (walls a.1).pairSpecial hn2 hT hs cheap a.2.1 a.2.2

/-- Each special-wall column costs at most `J` times the sum of the prices of its directions. -/
theorem poolSpsWith_cost {m : ℕ} (walls : Fin m → PoolWallWith hn C L hc hK root A)
    (a : poolAuxWith walls) :
    Diagram.costs ((offer root heads (fullLabels d C (T := T))).withAux
      fun a => (poolSpsWith hn2 hT hs cheap walls a).col c) c (.inr a) ≤
      (Column.J:ℝ) * (((C.fullPrescription T).links L hc hK).s ((walls a.1).dir a.2.1).1 +
        ((C.fullPrescription T).links L hc hK).s ((walls a.1).dir a.2.2).1) :=
  Special.col_cost_le (poolSpsWith hn2 hT hs cheap walls) c a ((C.fullPrescription T).links L hc hK).s
    (fun β v => by
      cases β
      · exact (flexArmWith_spec hn C L hc hK root hn2 hT hs A cheap ((walls a.1).flex a.2.1) v).2.2
      · exact (flexArmWith_spec hn C L hc hK root hn2 hT hs A cheap ((walls a.1).flex a.2.2) v).2.2)

/-- The present mass of a direction at its wall: its pool volume. -/
def PoolWallWith.mass (P : PoolWallWith hn C L hc hK root A) (j : Fin P.k) : ℝ :=
  ∑ h, ∑ t, A.a (P.dir j) h t

/-- The opposite cell of a direction. -/
def PoolWallWith.opp (P : PoolWallWith hn C L hc hK root A) (j : Fin P.k) : Finset (Cities n) :=
  Family.lift ((heads (P.dir j).1).side (!(P.dir j).2))

theorem PoolWallWith.mass_nonneg (P : PoolWallWith hn C L hc hK root A) (j : Fin P.k) :
    0 ≤ P.mass j :=
  sum_nonneg fun h _ => sum_nonneg fun t _ => A.nn _ h t

theorem PoolWallWith.opp_nonempty (P : PoolWallWith hn C L hc hK root A) (j : Fin P.k) :
    (P.opp j).Nonempty := by
  obtain ⟨u,hu⟩ := (Ret d hn keep htop hsingle).ne _ ((heads (P.dir j).1).head (!(P.dir j).2)).2
  exact ⟨u.castSucc,Family.mem_lift.mpr ⟨u,(heads (P.dir j).1).inside _ hu,rfl⟩⟩

/-- **A rule (i) certificate from the pool**: the retention condition `M_f > 1 + e`. -/
def PoolWallWith.toRuleOne {m : ℕ} (walls : Fin m → PoolWallWith hn C L hc hK root A) (t : Fin m)
    (hlast : Fin.last n ∉ (Ret d hn keep htop hsingle).cells.node
      ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w))
    (dinj : Function.Injective (walls t).dir)
    (big : cutSum (splitPoint x root) ((Ret d hn keep htop hsingle).cells.node
      ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w)) - 1 < ∑ j, (walls t).mass j)
    (price : ℝ) (hprice : ∀ j l, j ≠ l → (Column.J:ℝ) *
      (((C.fullPrescription T).links L hc hK).s ((walls t).dir j).1 +
        ((C.fullPrescription T).links L hc hK).s ((walls t).dir l).1) ≤ price) :
    RuleOne (headDiag hn C hc hn2 hT root hs) A (poolSpsWith hn2 hT hs cheap walls) where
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
  cost j l hjl := (poolSpsWith_cost hn2 hT hs cheap walls ⟨t,(j,l)⟩).trans (hprice j l hjl)

/-- **A rule (iii) certificate from the pool**: the retention conditions (no witness for every
admissible test and `cut − 2 ≤ M_f`), base price `2Js⁺` and excesses `J(s_j − s⁺)`. -/
def PoolWallWith.toRuleThree {m : ℕ} (walls : Fin m → PoolWallWith hn C L hc hK root A) (t : Fin m)
    (hlast : Fin.last n ∉ (Ret d hn keep htop hsingle).cells.node
      ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w))
    (hD : cutSum (splitPoint x root) ((Ret d hn keep htop hsingle).cells.node
      ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w)) ≤ 3)
    (hD2 : 2 ≤ cutSum (splitPoint x root) ((Ret d hn keep htop hsingle).cells.node
      ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w)))
    (sP : ℝ) (hsP0 : 0 ≤ sP)
    (hsP : ∀ j, sP ≤ ((C.fullPrescription T).links L hc hK).s ((walls t).dir j).1)
    (nowit : ∀ X : ↥(headTests hn C hc hn2 hT root hs (walls t).q),
      X.val.outside = insert (walls t).w X.val.inside →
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
    RuleThreeWall (headDiag hn C hc hn2 hT root hs) (headTests hn C hc hn2 hT root hs)
      (poolSpsWith hn2 hT hs cheap walls) x c where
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
    have h := poolSpsWith_cost hn2 hT hs cheap walls ⟨t,(j,l)⟩
    simp only at h
    linarith

/-- **A rule (ii) certificate from the pool**: for every admissible test of the wall, a flexible
direction with opposite cell inside and one with opposite cell outside. -/
def PoolWallWith.toRuleTwo {m : ℕ} (walls : Fin m → PoolWallWith hn C L hc hK root A) (t : Fin m)
    (sides : ∀ X : ↥(headTests hn C hc hn2 hT root hs (walls t).q),
      X.val.outside = insert (walls t).w X.val.inside →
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
    RuleTwo (headDiag hn C hc hn2 hT root hs) (headTests hn C hc hn2 hT root hs)
      (poolSpsWith hn2 hT hs cheap walls) x c where
  q := (walls t).q
  w := (walls t).w
  price := price
  pairs X hX hS := by
    obtain ⟨j,l,hjl,hj,hl⟩ := sides X (by convert hX) hS
    have hout := expand_insert_wall (H := (Ret d hn keep htop hsingle).cells) hX
    refine ⟨⟨t,(j,l)⟩,rfl,fun u hu => hj hu,fun u hu hmem => ?_,
      (poolSpsWith_cost hn2 hT hs cheap walls ⟨t,(j,l)⟩).trans (hprice j l hjl)⟩
    rw [hout,union_comm] at hmem
    exact (mem_compl.mp (hl hu)) hmem

end Reservations.Laminar
