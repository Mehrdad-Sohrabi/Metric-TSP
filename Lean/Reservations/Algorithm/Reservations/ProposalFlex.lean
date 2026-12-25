import Reservations.ProposalAutomatic
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Testing the manuscript split on the actual normalized live directions

Every positive lesser share is visible on any split separating
the two poles. Only remaining shares are counted, so these bounds
apply also when the split test counts additional removed shares.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Bands Grid HeadTripod HeadT1 HeadPole Column Exterior.Proposals
open scoped Classical
set_option maxHeartbeats 3100000
set_option maxRecDepth 6000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ) (P : d.Region)
local notation "𝕣" => Fin.last n
local notation "𝕄" => site_lossCell hn C L hc hK (T:=T) 𝕣 P
local notation "ℛ" => restricted hn C L hc hK (T:=T) 𝕣 en P
local notation "E" => Grid.excess x P.P
local notation "F" => Child.distribution E
local notation "δ" => freeDebt hn C L hc hK (T:=T) P + activeDebt hn C L hc hK (T:=T) m en a P


local notation "D" => actual hn C L hc hK (T:=T) en P
local notation "𝕦" => width hn C L hc hK (T:=T) 𝕣 P (Cell.live D)
local notation "𝕝" => amount hn C L hc hK (T:=T) 𝕣 P (Cell.live D)
local notation "𝕥" => Small.uncovered x P.P
local notation "𝕋" => Small.reserve x P.P

local notation "G" => edgeGraph (C.tree P)

def flexAmount (a b : Fin P.children.card) (A : Piece (n+1)) :=
  ∑ r ∈ (D).live, if (D).sees G a b r ∧ source C r ⊆ A then (D).mass r else 0

theorem lesser_covered {v w p q : Fin P.children.card}
    (hne : v ≠ w) (hpair : (D).large = {v,w})
    (hp : ((G).deleteEdges {s(p,q)}).Reachable p v)
    (hq : ((G).deleteEdges {s(p,q)}).Reachable q w) (A : Piece (n+1)) :
    2 * 𝕝 v w A ≤ flexAmount hn C L hc hK (T:=T) en P p q A := by
  have hv := (D).large_sub (show v ∈ (D).large by simp [hpair])
  have hw := (D).large_sub (show w ∈ (D).large by simp [hpair])
  have ht : ({v,w} : Finset _) ⊆ (D).rem := insert_subset hv (singleton_subset_iff.mpr hw)
  rw [amount,sources,sum_filter,sum_filter,flexAmount,Finset.mul_sum]
  refine sum_le_sum fun r hr => ?_
  have eq : less hn C L hc hK (T:=T) 𝕣 P v w r = min ((D).share r v) ((D).share r w) := by
    unfold actual
    split <;> rfl
  rw [eq]
  have nn : 0 ≤ if (D).sees G p q r ∧ source C r ⊆ A then (D).mass r else 0 := by
    split
    · exact (D).mass_nn hr
    exact le_rfl
  by_cases hs : 0 < min ((D).share r v) ((D).share r w)
  · rw [ite_eq_left hs]
    by_cases hr' : source C r ⊆ A
    · have h : (D).sees G p q r :=
        ⟨⟨v,hv,hp,(lt_min_iff.mp hs).1⟩,⟨w,hw,hq,(lt_min_iff.mp hs).2⟩⟩
      rw [ite_eq_left hr',ite_eq_left ⟨h,hr'⟩]
      have H := (sum_le_sum_of_subset_of_nonneg (f := (D).share r) ht
        (fun _ hj _ => (D).nonneg r hr _ hj)).trans ((D).row r hr)
      rw [sum_pair hne] at H
      linarith only [H,min_le_left ((D).share r v) ((D).share r w),
        min_le_right ((D).share r v) ((D).share r w)]
    rw [ite_eq_right hr',mul_zero]
    exact nn
  rw [ite_eq_right hs,mul_zero]
  exact nn

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.lesser_covered
