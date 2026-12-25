import Reservations.ProposalRateCaps
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Restoring the witness at an assigned member
The added charge is exp(−1) times the LP mass of the part of the
witness outside the first eligible ancestor.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small
open Finset TSPGap Exchange Admissible
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 5700
variable {n : ℕ} {x : Vec n} {P I C U V : Shore n} {r : Fin n}
  (hx : x ∈ subtourLP n) (G : Cell x r P I U V) {p q : Rate} {s : ℝ}

include hx in
theorem regain (hp : PoleBounds x P I U p) (hq : PoleBounds x P I V q)
    (cp : p.capped) (cq : q.capped) (C : Shore n) :
    p.term q (reward x P U I univ) ≤
      p.term q (reward x P U I C) + Real.exp (-1)*pairSum x U (I \ C) := by
  let a := p.inside*q.link*p.single
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg hp.inside_nn hq.link_nn) (h_nn hp.mass_nn)
  have hu : a ≤ Real.exp (-1) := by
    have hd : p.inside*q.link ≤ 1 :=
      (mul_le_of_le_one_right hp.inside_nn cq.2).trans cp.1
    have h' := (mul_le_of_le_one_left (h_nn hp.mass_nn) hd).trans (h_max p.mass)
    simp only [h,one_mul] at h'
    exact h'
  have hn := pnn hx U (I \ C)
  have diff : reward x P U I univ ≤ reward x P U I C + pairSum x U (I \ C) := by
    unfold reward
    rw [inter_univ]
    exact max_le (add_nonneg (le_max_left _ _) hn)
      (by linarith only [witness_loss x I C U,le_max_right (0:ℝ) (1-(pairSum x U Pᶜ - pairSum x U (I ∩ C)))])
  change a * _ ≤ a * _ + _
  linarith only [mul_le_mul_of_nonneg_left diff ha,mul_le_mul_of_nonneg_right hu hn]

include hx G in
theorem Cell.assigned (R : Rates x P I C U V s p q) (cp : p.capped) (cq : q.capped) :
    Rates x P I univ U V (s + Real.exp (-1)*pairSum x P (I \ C)) p q := by
  refine ⟨R.left,R.right,R.links,R.exits,?_⟩
  let D := 1 - (ex x P + ex x I)/2
  have dn : 0 ≤ D := pb_nn G.cap (by linarith only [G.witness,G.j0 hx])
  have du : D ≤ 1 := by unfold D; linarith only [G.e0 hx,G.a0 hx]
  have h₁ := mul_le_mul_of_nonneg_left (regain hx R.left R.right cp cq C) dn
  have h₂ := mul_le_mul_of_nonneg_left (regain hx R.right R.left cq cp C) dn
  have h₃ : D*(Real.exp (-1)*(pairSum x U (I \ C)+pairSum x V (I \ C))) ≤
      Real.exp (-1)*pairSum x P (I \ C) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (G.both_amounts hx _)
      (Real.exp_pos _).le) dn).trans (mul_le_of_le_one_left
        (mul_nonneg (Real.exp_pos _).le (pnn hx _ _)) du)
  unfold D at h₁ h₂ h₃
  linarith only [R.lower,h₁,h₂,h₃]

theorem rates_term (R : Rates x P I C U V s p q) :
    fullTerm (ex x P) (ex x I) (physical x P I C U p) (physical x P I C V q) ≤ s := by
  unfold fullTerm prob Pole.term Pole.saving Pole.w
  dsimp only [physical,outside]
  have h (a b : ℝ) : a - (b - 1) = 1 - (b - a) := by ring
  rw [h (pairSum x U _),h (pairSum x V _)]
  exact R.lower

end Reservations.Exterior.Proposals.Small
#print axioms Reservations.Exterior.Proposals.Small.Cell.assigned
#print axioms Reservations.Exterior.Proposals.Small.rates_term
