import Reservations.SiteStopCases
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Applying the principal-component test to the actual retained diagram
The ownership and the side of the paid label are extracted from the same
erased pool as the stopping inequality.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins Assembly HeadT1
set_option maxHeartbeats 4000000
set_option maxRecDepth 8200

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n)
local notation "𝔹" => Fin (Fintype.card C.Edge + Finset.card (zeroEdges c T))
variable {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
local notation "𝕂" => Ret d hn keep htop hsingle

def RegionalStop (heads : 𝔹 → Heads 𝕂) : Prop :=
  ∀ {U : Piece n}, geometricStop L U → ∀ {q : (𝕂).Node} {X : Test ((𝕂).Child q)},
    X.Valid (virtualAdj heads q) → ∀ (j : Fin (Fintype.card C.Edge)) (b : Bool),
    q = (heads (Fin.castAdd (zeroEdges c T).card j)).owner →
    (heads (Fin.castAdd (zeroEdges c T).card j)).side b = U →
    (∀ v ∈ (𝕂).cells.expand X.outside, v ∉ (𝕂).cells.expand X.inside → v ∈ Family.lift U) →
    ((𝕂).cells.expand X.inside \ Family.lift U).Nonempty → root ∉ U →
    Fin.last n ∉ (𝕂).cells.expand X.inside \ Family.lift U →
    1 ≤ pairSum (splitPoint x root) ((𝕂).cells.expand X.inside \ Family.lift U)
      (Family.lift U ∪ ((𝕂).cells.expand X.inside \ Family.lift U))ᶜ

theorem safe_geometric (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
    (erase : Dir 𝔹 → Prop) (z : ℝ)
    (reg : RegionalStop hn C L root (T:=T)
      (paperHeadsWith hn (keep := initKeep x root (Retention.eta z))
        (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C
        (sitePortion (T := T) C) hT root)) :
    Stops hn C L hc hK (stoppedLifts L root) hn2 hT root erase z := by
  let heads := paperHeadsWith hn (keep := initKeep x root (Retention.eta z))
        (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C
        (sitePortion (T := T) C) hT root
  let HS : HeadSpec hn C heads := paperHeadsWith_spec hn C (sitePortion (T := T) C) hT root
  let DD := diagramWith hn root (fullLabels d C (T := T)) HS hn2 hT hc
  let A := (sitePool hn (keep := initKeep x root (Retention.eta z))
        (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT root).erase erase
  change ∀ l, A.Payable DD l → ¬stoppedLifts L root (DD.tail l.1)
  rintro l hl ⟨U,hu,_,hr,hg⟩
  obtain ⟨q,X,valid,own,w,ne,last,lo⟩ := A.payable_shore DD
    (diagramWith_virtual hn root (fullLabels d C (T := T)) HS hn2 hT hc) hl hu.symm
  obtain ⟨j,hj⟩ := paid_index hn C L hc hK root (keep := initKeep x root (Retention.eta z))
        (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) hT erase l hl.positive
  have hs : (heads l.1.1).side (!l.1.2) = U := by
    apply lift_inj
    rw [hu]
    ext v
    rw [Diagram.tail,Set.mem_toFinset]
    exact Iff.rfl
  have hq : q = (heads l.1.1).owner := own
  rw [hj] at hq hs
  exact lo.not_ge (reg hg (X:=X) valid j (!l.1.2) hq hs w ne hr last)

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.safe_geometric
