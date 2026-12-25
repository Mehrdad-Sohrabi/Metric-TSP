import Reservations.ProposalExitShift
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The two link alternatives on an admissible witness in the original cities
All rates here come from the same maximum-entropy-limit tree law.
The selected pole's factor uses the link probability of the opposite pole.
-/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Trees.Conditioned Trees.Count
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300

structure Rate where
  inside : ℝ
  link : ℝ
  mass : ℝ

def Rate.single (p : Rate) := p.mass * Real.exp (-p.mass)
def Rate.term (p q : Rate) (w : ℝ) := p.inside * q.link * p.single * w

variable {n : ℕ}
def ex (x : Vec n) (P : Shore n) := cutSum x P - 2
def outside (x : Vec n) (P U : Shore n) := pairSum x U Pᶜ

structure PoleBounds (x : Vec n) (P I U : Shore n) (p : Rate) : Prop where
  inside_nn : 0 ≤ p.inside
  link_nn : 0 ≤ p.link
  mass_nn : 0 ≤ p.mass
  inside_lower : outside x P U - ex x U - ex x P/2 ≤ p.inside
  link_upper : p.link ≤ pairSum x U I
  mass_lower : outside x (P ∪ I) U - ex x (P ∪ I)/2 ≤ p.mass
  mass_upper : p.mass ≤ outside x (P ∪ I) P

structure Rates (x : Vec n) (P I C U V : Shore n) (score : ℝ) (p q : Rate) : Prop where
  left : PoleBounds x P I U p
  right : PoleBounds x P I V q
  links : (pairSum x U I - p.link) + (pairSum x V I - q.link) ≤ (ex x P + ex x I)/2
  exits : outside x (P ∪ I) U + outside x (P ∪ I) V - ex x (P ∪ I)/2 ≤ p.mass + q.mass
  lower : (1 - (ex x P + ex x I)/2) *
    (p.term q (reward x P U I C) + q.term p (reward x P V I C)) ≤ score

variable {x : Vec (n+1)} {P I U V Q : Shore n} (hx : x ∈ subtourLP (n+1))
  (μ : TreeDist n (internal x))

def measured (P I U : Shore n) (h : 0 < μ.probEvent (InducesTreeOn (P ∪ I))) : Rate :=
  ⟨crossingProb μ P U,linkProb μ P I U,exitMass hx μ (P ∪ I) U h⟩

theorem on_union (P I : Shore n) : up (P ∪ I) = up P ∪ up I := Finset.image_union _ _

theorem measured_bound (hμ : IsMaxEntropyLimit μ)
    (hi : I.Nonempty) (hd : Disjoint I P) (hu : U ⊆ P)
    (hu' : U.Nonempty) (ho : (P \ U).Nonempty)
    (pos : 0 < μ.probEvent (InducesTreeOn P)) (joint : 0 < base μ P I)
    (both : 0 < μ.probEvent (InducesTreeOn (P ∪ I))) :
    PoleBounds x (up P) (up I) (up U) (measured hx μ P I U both) := by
  have hp := hu'.mono hu
  have all := hp.mono (subset_union_left (s₂:=I))
  refine ⟨crossing_nn μ P U,link_nn μ P I U,exit_nonnegative hx μ _ _ both,
    crossing_bound hx μ hμ pos hu hu' ho,
    sub_nonneg.mp (linkLoss_nn μ hμ hp hi hd joint hu),?_,?_⟩
  · rw [← on_union]
    exact sub_le_comm.mp (exitLoss_le hx μ hμ all both (hu.trans subset_union_left))
  rw [← on_union]
  exact exit_upper hx μ hμ hp both hu

theorem measured_term (hμ : IsMaxEntropyLimit μ) (hp : P.Nonempty)
    (h : 0 < μ.probEvent (InducesTreeOn (P ∪ I))) (U V : Shore n)
    (C : Shore (n+1)) (cap : exitMass hx μ (P ∪ I) U h ≤ 1.4) :
    (measured hx μ P I U h).term (measured hx μ P I V h)
      (reward x (up P) (up U) (up I) C) ≤ product hx μ P I U V C h :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (exit_bern hx μ hμ (hp.mono subset_union_left) U h cap)
    (mul_nonneg (crossing_nn μ P U) (link_nn μ P I V))) (le_max_left _ _)

include hx in
theorem witness_excess (hp : P.Nonempty)
    (side : Admissible.Side x (up P) (Fin.last n) (up I)) :
    0 ≤ excess x I ∧ 0 ≤ excess x (P ∪ I) ∧ excess x I + excess x (P ∪ I) < excess x P ∧
    pairSum x (up P) (up (P ∪ I))ᶜ ≤ 1 + excess x P := by
  have h1 := Admissible.cut_ge hx side.ne side.root
  have h2 := Admissible.cut_ge hx (show (up (P ∪ I)).Nonempty from
    (hp.mono subset_union_left).image Fin.castSucc) (away_last _)
  have h3 := Admissible.missing_eq (x:=x) side.off
  rw [Admissible.missing,cutSum_compl,← on_union] at h3
  have h4 := side.small
  rw [← on_union] at h4
  have h5 := side.into hx
  have hd : Disjoint (up I) (up P ∪ up I)ᶜ :=
    disjoint_left.mpr fun _ h h' => mem_compl.mp h' (mem_union_right _ h)
  have he := Admissible.cut_two (x:=x) hd
    (by rw [Admissible.compl_side side.off.symm,union_comm (up I) (up P)] :
      (up P)ᶜ = up I ∪ (up P ∪ up I)ᶜ)
  rw [pairSum_comm x (up P) (up I),← on_union] at he
  change 0 ≤ cutSum x (up I) - 2 ∧ 0 ≤ cutSum x (up (P ∪ I)) - 2 ∧
    cutSum x (up I) - 2 + (cutSum x (up (P ∪ I)) - 2) < cutSum x (up P) - 2 ∧
    pairSum x (up P) (up (P ∪ I))ᶜ ≤ 1 + (cutSum x (up P) - 2)
  refine ⟨sub_nonneg.mpr h1,sub_nonneg.mpr h2,?_,?_⟩ <;> linarith only [h3,h4,h5,he]

theorem with_witness (hμ : IsMaxEntropyLimit μ) (hp : P.Nonempty) (hi : I.Nonempty)
    (hd : Disjoint I P) (hu : U ⊆ P) (hv : V ⊆ P) (hv' : Disjoint V U)
    (hU : U.Nonempty) (hV : V.Nonempty)
    (side : Admissible.Side x (up P) (Fin.last n) (up I))
    (small : excess x P ≤ 0.4) (C : Shore (n+1)) :
    ∃ p q, Rates x (up P) (up I) C (up U) (up V)
      (expected hx μ (up P) (up I) C (up U) (up V)) p q := by
  obtain ⟨a0,j0,haj,ymax⟩ := witness_excess hx hp side
  have pos := tree_probability_pos hx μ P hp (by linarith only [small])
  have joint : 0 < base μ P I := lt_of_lt_of_le (by linarith only [haj,j0,small])
    (joint_probability hx μ P I hp hi)
  have both := tree_probability_pos hx μ (P ∪ I) (hp.mono subset_union_left)
    (by linarith only [haj,a0,small])
  have om {A B : Shore n} (hd : Disjoint A B) (hb : B ⊆ P) (hn : B.Nonempty) :
      (P \ A).Nonempty := by
    obtain ⟨v,hv⟩ := hn
    exact ⟨v,mem_sdiff.mpr ⟨hb hv,disjoint_left.mp hd.symm hv⟩⟩
  refine ⟨_,_,measured_bound hx μ hμ hi hd hu hU (om hv'.symm hv hV) pos joint both,
    measured_bound hx μ hμ hi hd hv hV (om hv' hu hU) pos joint both,
    linkLoss_bound hx μ hμ hp hi hd joint hv hu hv'.symm,?_,?_⟩
  · have h := exitLoss_sum hx μ hμ (hp.mono subset_union_left) both
      (hv.trans subset_union_left) (hu.trans subset_union_left) hv'.symm
    rw [← on_union]
    unfold exitLoss at h
    unfold outside measured ex
    change _ + _ - (cutSum x (up (P ∪ I)) - 2)/2 ≤ _ + _
    change _ + _ ≤ (cutSum x (up (P ∪ I)) - 2)/2 at h
    linarith only [h]
  have cap : pairSum x (up P) (up (P ∪ I))ᶜ ≤ 1.4 := by linarith only [ymax,small]
  refine le_trans ?_ (head_product hx μ hμ hp hi hd hu hv hv' pos joint both C)
  refine mul_le_mul_of_nonneg_left ?_ (by linarith only [haj,j0,small] :
    0 ≤ 1 - (excess x P + excess x I)/2)
  exact add_le_add (measured_term hx μ hμ hp both U V C
    ((exit_upper hx μ hμ hp both hu).trans cap)) (measured_term hx μ hμ hp both V U C
    ((exit_upper hx μ hμ hp both hv).trans cap))

end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.with_witness
