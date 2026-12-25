import Reservations.WallWide
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! On a single pool of columns, each wall of rule (i) or (iii) gives
a WideWall with the budget used by the existing rule (iii) constructor. -/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 4000000

section Pool
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
  (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (root : Fin n)
  {heads : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn keep htop hsingle)}
variable {hn C L hc hK root}
variable (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (hs : HeadSpec hn C heads)
  {A : PrimaryFlow (offer root heads (fullLabels d C (T := T))) x c
    ((C.fullPrescription T).links L hc hK).s}
  (cheap : ∀ l, 0 < A.weight l → Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
    (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1)
def PoolWallWith.toWide {m : ℕ} (walls : Fin m → PoolWallWith hn C L hc hK root A) (t : Fin m)
    (hlast : Fin.last n ∉ (Ret d hn keep htop hsingle).cells.node
      ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w))
    (hD : cutSum (splitPoint x root) ((Ret d hn keep htop hsingle).cells.node
      ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w)) ≤ 4)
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
    WideWall (headDiag hn C hc hn2 hT root hs) (headTests hn C hc hn2 hT root hs)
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


end Pool

section Generic
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
  (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
  (root : Fin n)
  {heads : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn keep htop hsingle)}

/-- The budget of the rule (i) or (iii) certificate of a pool wall is `budget3`. -/
theorem PoolWallWith.toWide_budget (hs : HeadSpec hn C heads)
    {A : PrimaryFlow (offer root heads (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s}
    (cheap : ∀ l, 0 < A.weight l → Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
      (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1)
    {m : ℕ} (walls : Fin m → PoolWallWith hn C L hc hK root A) (t : Fin m) (hlast hD hD2)
    (sP : ℝ) (hsP0 hsP nowit big) :
    (PoolWallWith.toWide hn2 hT hs cheap walls t hlast hD hD2 sP hsP0 hsP nowit big).budget =
      (walls t).budget3 sP := rfl

end Generic
end Reservations.Laminar
#print axioms Reservations.Laminar.PoolWallWith.toWide_budget
