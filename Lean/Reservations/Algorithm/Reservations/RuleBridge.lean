import Reservations.PresentMass
import Reservations.SpecialPoolCover
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# From the retention rules to pool walls: chain-pool facts

The facts about the chain pool of the common portions that turn the retention rules, stated with
present masses, into pool walls (`PoolWallWith`):

* `Family.exists_parent`: a member strictly below another has a parent;
* `nonempty_of_cut`: a wall whose cut exceeds two is nonempty;
* `chainHeads_side_paid`, `chainHeads_head_paid`: in a paid direction carrying mass the chain heads
  have the adjacency's sides and the head `A*`;
* `chainPoolAt_entry`, `rootFree_paid`, `entry_of_mass`: mass landing in a part of `A*` is carried
  there by the chain pool;
* `flexWith_of_flex`: a direction flexible on a split (positive mass on both sides) is flexible for
  the pool (`FlexWith`);
* `chainPoolAt_mass`: the pool volume of a direction with `A* = D` is its mass landing in `D`.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

namespace Family
variable {n : ℕ} (L : Family n)

/-- **A member strictly below another has a parent.** -/
theorem exists_parent {p q : L.Node} (h : p < q) : ∃ r : L.Node, p ∈ L.children r := by
  obtain ⟨r,hr,hmin⟩ := (univ.filter fun r : L.Node => p < r).exists_min_image
    (fun r => r.val.card) ⟨q,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  refine ⟨r,L.mem_children.mpr ⟨(mem_filter.mp hr).2,fun r' h1 h2 => ?_⟩⟩
  have h3 := hmin r' (mem_filter.mpr ⟨mem_univ _,h1⟩)
  have h4 := card_lt_card (L.lt_iff.mp h2)
  omega

end Family

/-- A wall whose cut exceeds two is nonempty. -/
theorem nonempty_of_cut {n : ℕ} {y : Sym2 (Fin (n+1)) → ℝ} {D : Finset (Fin n)}
    (h : 2 < cutSum y (Family.lift D)) : D.Nonempty := by
  rcases D.eq_empty_or_nonempty with rfl|hD
  · exfalso
    have h0 : cutSum y (Family.lift (∅ : Finset (Fin n))) = 0 := by
      rw [cutSum_eq_pairSum]
      simp [pairSum,Family.lift]
    linarith
  · exact hD

section Bridge
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
  (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (hT : IsKruskal (-c) T) (root : Fin n)

/-- The weights of paid link `j` for the common portions. -/
abbrev commonW (j : Fin (Fintype.card C.Edge)) : Label n → ℝ :=
  paidWeights C (portionAt (T := T) C L hc hK) root j

theorem commonW_nonneg (j : Fin (Fintype.card C.Edge)) (e : Label n) :
    0 ≤ commonW (T := T) C L hc hK root j e :=
  paidWeights_nonneg C (portionAt (T := T) C L hc hK) root
    (fun _ e => ((C.fullPrescription T).links L hc hK).nn _ e) j e

theorem chainHeads_side_paid (j : Fin (Fintype.card C.Edge)) (b : Bool) :
    (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C
      (portionAt (T := T) C L hc hK) hT root (Fin.castAdd _ j)).side b =
      sideOf (paidAdj C j) b := by
  rw [chainHeads_paid,chainPaid_side]

/-- In a paid direction carrying mass the chain head is `A*`. -/
theorem chainHeads_head_paid (j : Fin (Fintype.card C.Edge)) (b : Bool)
    (pos : 0 < massIn (paidAdj C j) (commonW (T := T) C L hc hK root j) root b
      (sideOf (paidAdj C j) b)) :
    ((chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C
      (portionAt (T := T) C L hc hK) hT root (Fin.castAdd _ j)).head b).val =
      (starOf hn (keep := keep) (paidAdj C j) (commonW (T := T) C L hc hK root j) root b).val := by
  rw [chainHeads_paid,chainPaid_head_star hn (paidAdj C j) (commonW (T := T) C L hc hK root j)
    root b pos]
  rfl

theorem chainPoolAt_entry (dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card)))
    (u v : Fin n) :
    (chainPoolAt hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root).a dd
        u.castSucc v.castSucc =
      if PoolPair root (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C
          (portionAt (T := T) C L hc hK) hT root) dd u v
      then rootFree (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C
          (portionAt (T := T) C L hc hK) hT root) root (portionAt (T := T) C L hc hK) dd.1 s(u,v)
      else 0 :=
  pool_cs _ dd u v

theorem rootFree_paid (j : Fin (Fintype.card C.Edge)) (e : Label n) :
    rootFree (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C
      (portionAt (T := T) C L hc hK) hT root) root (portionAt (T := T) C L hc hK)
        (Fin.castAdd _ j) e =
      commonW (T := T) C L hc hK root j e := by
  unfold rootFree
  rw [chainHeads_paid,(chainPaid_spec hn _ _ root).1,(chainPaid_spec hn _ _ root).2.1]
  rfl

/-- **Mass landing in part of `A*` is carried there by the chain pool.** -/
theorem entry_of_mass {j : Fin (Fintype.card C.Edge)} {b : Bool} {S : Finset (Fin n)}
    (hS : S ⊆ (starOf hn (keep := keep) (paidAdj C j) (commonW (T := T) C L hc hK root j) root
      b).val)
    (hpos : 0 < massIn (paidAdj C j) (commonW (T := T) C L hc hK root j) root b S) :
    ∃ u ∈ S, ∃ v : Fin n, 0 < (chainPoolAt hn (keep := keep) (htop := htop) (hsingle := hsingle)
      C L hc hK hT root).a (Fin.castAdd _ j,b) u.castSucc v.castSucc := by
  have fnn := commonW_nonneg (T := T) C L hc hK root j
  obtain ⟨e,⟨u,hu,v,hv,hur,hvr,he⟩,hfe⟩ : ∃ e, (∃ u ∈ S, ∃ v ∈ sideOf (paidAdj C j) (!b),
      u ≠ root ∧ v ≠ root ∧ s(u,v) = e) ∧ 0 < commonW (T := T) C L hc hK root j e := by
    by_contra hcon
    push Not at hcon
    have : massIn (paidAdj C j) (commonW (T := T) C L hc hK root j) root b S ≤ 0 :=
      Finset.sum_nonpos fun e _ => by
        split_ifs with h
        · exact hcon e h
        · exact le_rfl
    linarith
  have hside : 0 < massIn (paidAdj C j) (commonW (T := T) C L hc hK root j) root b
      (sideOf (paidAdj C j) b) :=
    hpos.trans_le (massIn_mono _ fnn root b
      (hS.trans (starOf_sub hn (hsingle := hsingle) _ _ root b)))
  refine ⟨u,hu,v,?_⟩
  have hpair : PoolPair root (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C
      (portionAt (T := T) C L hc hK) hT root) (Fin.castAdd _ j,b) u v := by
    refine ⟨?_,?_,hur,hvr⟩
    · show u ∈ ((chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C
        (portionAt (T := T) C L hc hK) hT root (Fin.castAdd _ j)).head b).val
      rw [chainHeads_head_paid hn C L hc hK hT root j b hside]
      exact hS hu
    · show v ∈ (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C
        (portionAt (T := T) C L hc hK) hT root (Fin.castAdd _ j)).side (!b)
      rw [chainHeads_side_paid]
      exact hv
  rw [chainPoolAt_entry,ite_eq_left hpair]
  show 0 < rootFree (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C
      (portionAt (T := T) C L hc hK) hT root) root (portionAt (T := T) C L hc hK)
        (Fin.castAdd _ j) s(u,v)
  rw [rootFree_paid,he]
  exact hfe

/-- **Flexible directions are flexible for the pool.** A paid direction with `A* = R.P` and
positive mass on both sides of a split of `R` carries pool mass from both sides. -/
theorem flexWith_of_flex {j : Fin (Fintype.card C.Edge)} {b : Bool} {R : d.Region}
    {a a' : Fin R.children.card}
    (hstar : (starOf hn (keep := keep) (paidAdj C j) (commonW (T := T) C L hc hK root j) root
      b).val = R.P)
    (h1 : 0 < massIn (paidAdj C j) (commonW (T := T) C L hc hK root j) root b
      (regionSide C R a a'))
    (h2 : 0 < massIn (paidAdj C j) (commonW (T := T) C L hc hK root j) root b
      (regionSide C R a' a)) :
    FlexWith hn C L hc hK root (chainPoolAt hn (keep := keep) (htop := htop) (hsingle := hsingle)
      C L hc hK hT root) (Fin.castAdd _ j,b) R a a' := by
  intro v
  cases v
  · obtain ⟨u,hu,t,ht⟩ := entry_of_mass hn C L hc hK hT root
      (by rw [hstar]; exact regionSide_sub C R a a') h1
    exact ⟨u.castSucc,t.castSucc,ht,Family.mem_lift.mpr ⟨u,hu,rfl⟩⟩
  · obtain ⟨u,hu,t,ht⟩ := entry_of_mass hn C L hc hK hT root
      (by rw [hstar]; exact regionSide_sub C R a' a) h2
    exact ⟨u.castSucc,t.castSucc,ht,Family.mem_lift.mpr ⟨u,hu,rfl⟩⟩

/-- The pool volume of a paid direction with `A* = D` is its mass landing in `D`. -/
theorem chainPoolAt_mass {j : Fin (Fintype.card C.Edge)} {b : Bool} {D : Finset (Fin n)}
    (hstar : (starOf hn (keep := keep) (paidAdj C j) (commonW (T := T) C L hc hK root j) root
      b).val = D) :
    volume ((chainPoolAt hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
      root).a (Fin.castAdd _ j,b)) =
      massIn (paidAdj C j) (commonW (T := T) C L hc hK root j) root b D := by
  rw [← hstar]
  exact chain_vol_eq hn C (portionAt (T := T) C L hc hK) L hc hK hT root _ _ _ _ j b

end Bridge

end Reservations.Laminar
