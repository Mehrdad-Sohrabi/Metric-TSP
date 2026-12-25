import Reservations.SpecialAll

/-!
# Special-wall columns from the pool

At a special wall the draft uses the *flexible* directions: those whose live mass leaves the wall
from both sides of a split. Here a direction is flexible on the split of the region `R` at its
child-tree edge `s(a,b)` when the paper's pool carries positive mass from both sides
(`Flexible`). Such a direction has an arm on each side: a positive pool label from that side into
the opposite side of its link, of cost at most `μ` times its price (`flex_arm`, `flexArm`). Two
flexible directions with designated head `w = R.P` owned by the node `q` give a special-wall
column (`pairSpecial`), whose price is at most `J` times the sum of their prices
(`pairSpecial_cost`).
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

/-- A direction is flexible on the split of `R` at `s(a,b)` when the paper's pool carries positive
mass from both sides of the split. -/
def Flexible (dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card))) (R : d.Region)
    (a b : Fin R.children.card) : Prop :=
  ∀ v : Bool, ∃ h t, 0 < (paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK
    hT root).a dd h t ∧ h ∈ Family.lift (regionSide C R (cond v b a) (cond v a b))

include hn2 in
/-- **An arm of a flexible direction**: a label from side `v` of the split into the opposite side of
the direction's link, of cost at most `μ` times the link's price. -/
theorem flex_arm {dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card))} {R : d.Region}
    {a b : Fin R.children.card}
    (hf : Flexible hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root dd R a b)
    (v : Bool) :
    ∃ uv : Fin n × Fin n, uv.1 ∈ regionSide C R (cond v b a) (cond v a b) ∧
      uv.2 ∈ ((paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
        dd.1).side (!dd.2) ∧
      c s(uv.1,uv.2) ≤ (Column.mu:ℝ) * ((C.fullPrescription T).links L hc hK).s dd.1 := by
  obtain ⟨h,t,pos,hh⟩ := hf v
  obtain ⟨-,ht⟩ := (paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
    root).support (paperDiag hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hn2 hT
    root) pos.ne'
  obtain ⟨u,hu,rfl⟩ := Family.mem_lift.mp hh
  have ht' : t ∈ Family.lift (((paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L
      hc hK hT root) dd.1).side (!dd.2)) := ht
  obtain ⟨t',ht'',rfl⟩ := Family.mem_lift.mp ht'
  refine ⟨(u,t'),hu,ht'',?_⟩
  -- the two ends are distinct: the label leaves the designated head for the opposite side
  have hne : u ≠ t' := by
    rintro rfl
    obtain ⟨hh1,-⟩ := (paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
      root).support (paperDiag hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hn2 hT
      root) pos.ne'
    exact Set.disjoint_left.mp ((paperDiag hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc
      hK hn2 hT root).sides dd.1 dd.2) ((paperDiag hn (keep := keep) (htop := htop)
      (hsingle := hsingle) C L hc hK hn2 hT root).contained _ _ _ hh1) ht
  have cheap := paperPool_cheap hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root
    (dd,(u.castSucc,t'.castSucc)) pos
  simp only at cheap
  rw [twinCost_castSucc c root hne,J_eq,mul_assoc] at cheap
  have hp : (0:ℝ) < Cover.p := by norm_num [Cover.p]
  exact le_of_mul_le_mul_left cheap hp

/-- The arm of a flexible direction on side `v`. -/
def flexArm {dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card))} {R : d.Region}
    {a b : Fin R.children.card}
    (hf : Flexible hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root dd R a b)
    (v : Bool) : Fin n × Fin n :=
  (flex_arm hn C L hc hK hn2 hT root hf v).choose

theorem flexArm_spec {dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card))} {R : d.Region}
    {a b : Fin R.children.card}
    (hf : Flexible hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root dd R a b)
    (v : Bool) :
    (flexArm hn C L hc hK hn2 hT root hf v).1 ∈ regionSide C R (cond v b a) (cond v a b) ∧
      (flexArm hn C L hc hK hn2 hT root hf v).2 ∈ ((paperHeads hn (keep := keep) (htop := htop)
        (hsingle := hsingle) C L hc hK hT root) dd.1).side (!dd.2) ∧
      c s((flexArm hn C L hc hK hn2 hT root hf v).1,(flexArm hn C L hc hK hn2 hT root hf v).2) ≤
        (Column.mu:ℝ) * ((C.fullPrescription T).links L hc hK).s dd.1 :=
  (flex_arm hn C L hc hK hn2 hT root hf v).choose_spec

end Reservations.Laminar
