import Reservations.ProposalOuter
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The product inequality of §8 for the actual proposal score
The expectation uses the original maximum-entropy-limit law and both
independent root labels. The two alternatives are mutually exclusive.
-/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Trees.Conditioned Trees.Count
open scoped Classical
set_option maxHeartbeats 3400000
set_option maxRecDepth 5300
variable {n : ℕ} {x : Vec (n+1)} {P I U V Q : Shore n} (hx : x ∈ subtourLP (n+1))
  (μ : TreeDist n (internal x))

def exitProb (Q U : Shore n) (both : 0 < μ.probEvent (InducesTreeOn Q)) :=
  (draws Q hx μ both).avg
    (fun z => if total (outer (up Q) (up U)) z = 1 then (1:ℝ) else 0)

def exitMass (Q U : Shore n) (both : 0 < μ.probEvent (InducesTreeOn Q)) :=
  (draws Q hx μ both).avg (fun z => (total (outer (up Q) (up U)) z : ℝ))

theorem exit_nn (Q U : Shore n) (both : 0 < μ.probEvent (InducesTreeOn Q)) :
    0 ≤ exitProb hx μ Q U both :=
  sum_nonneg fun _ _ => mul_nonneg ((draws Q hx μ both).nonneg _) (ite_nonneg zero_le_one le_rfl)

theorem exit_bern (hμ : IsMaxEntropyLimit μ) (hQ : Q.Nonempty) (U : Shore n)
    (both : 0 < μ.probEvent (InducesTreeOn Q)) (hm : exitMass hx μ Q U both ≤ 1.4) :
    exitMass hx μ Q U both * Real.exp (-(exitMass hx μ Q U both)) ≤ exitProb hx μ Q U both :=
  ((sampled_bernoulli Q hx μ hμ hQ both (outer (up Q) (up U))).lower rfl).2 hm

def branch (P I U V : Shore n) (T : Sample n) (i j : RootLabel n) :=
  if prepared P I U V T.val ∧ exitEvent (P ∪ I) U i j T.val then (1:ℝ) else 0

def base (P I : Shore n) :=
  μ.probEvent (fun T => InducesTreeOn P T ∧ InducesTreeOn I T)

theorem branch_factor (hμ : IsMaxEntropyLimit μ) (hp : P.Nonempty) (hi : I.Nonempty)
    (hd : Disjoint I P) (hu : U ⊆ P) (hv : V ⊆ P)
    (pos : 0 < μ.probEvent (InducesTreeOn P)) (joint : 0 < base μ P I)
    (both : 0 < μ.probEvent (InducesTreeOn (P ∪ I))) :
    splitMean hx (asLaw μ) (branch P I U V) =
      base μ P I * crossingProb μ P U * linkProb μ P I V * exitProb hx μ (P ∪ I) U both := by
  let D := outer (up (P ∪ I)) (up U)
  let f (z : Triple n) := if total D z = 1 then (1:ℝ) else 0
  have h (i j : RootLabel n) :
      (asLaw μ).avg (fun T => branch P I U V T i j) =
        base μ P I * crossingProb μ P U * linkProb μ P I V *
        (onRegion μ (P ∪ I) both).avg (fun T => f ((T,i),j)) := by
    unfold branch
    rw [asLaw_event μ (fun T => prepared P I U V T ∧ exitEvent (P ∪ I) U i j T)]
    rw [exterior_factor μ hμ hp hi hd hv pos joint both U
      (exit_determined (hu.trans subset_union_left) i j)]
    unfold f D base
    simp_rw [exit_event]
  change _ = _ * (draws (P ∪ I) hx μ both).avg f
  rw [split_reverse,draws_avg,split_reverse]
  simp_rw [h,Law.avg_smul]

def branchScore (x : Vec (n+1)) (P I U V : Shore n) (C : Shore (n+1))
    (T : Sample n) (i j : RootLabel n) :=
  reward x (up P) (up U) (up I) C * branch P I U V T i j

theorem score_le (hp : P.Nonempty) (hi : I.Nonempty) (hd : Disjoint I P)
    (hu : U ⊆ P) (hv : V ⊆ P) (hv' : Disjoint V U) (C : Shore (n+1))
    (T : Sample n) (i j : RootLabel n) :
    branchScore x P I U V C T i j + branchScore x P I V U C T i j ≤
      realizedScore x (sampled T i j) (up P) (up I) C (up U) (up V) := by
  have ha := fun (h : prepared P I U V T.val ∧ exitEvent (P ∪ I) U i j T.val) =>
    occurrence hp hi hd hu hv hv' h.1 h.2
  have hb := fun (h : prepared P I V U T.val ∧ exitEvent (P ∪ I) V i j T.val) =>
    occurrence hp hi hd hv hu hv'.symm h.1 h.2
  have ht : ForestAway (sampled T i j) (Fin.last n) := fun _ he hf => sample_split he hf
  unfold branchScore branch realizedScore proposed pole
  by_cases h : Occurs (sampled T i j) (up P) (up I) (up U) (up V)
  · have h' := h.asymmetric ht (upper_disjoint hd) (away_last _) (away_last _)
      (upper_sub hu) (upper_sub hv) (upper_disjoint hv')
    rw [ite_eq_right (mt hb h'),ite_eq_left (Or.inl h),ite_eq_left h,mul_zero,add_zero]
    split
    · rw [mul_one]
    rw [mul_zero]
    exact le_max_left _ _
  rw [ite_eq_right (mt ha h),ite_eq_right h,mul_zero,zero_add]
  by_cases h' : Occurs (sampled T i j) (up P) (up I) (up V) (up U)
  · rw [ite_eq_left (Or.inr h')]
    split
    · rw [mul_one]
    rw [mul_zero]
    exact le_max_left _ _
  rw [ite_eq_right (mt hb h'),ite_eq_right (not_or_intro h h'),mul_zero]

def product (P I U V : Shore n) (C : Shore (n+1))
    (both : 0 < μ.probEvent (InducesTreeOn (P ∪ I))) :=
  crossingProb μ P U * linkProb μ P I V * exitProb hx μ (P ∪ I) U both *
    reward x (up P) (up U) (up I) C

theorem product_nn (P I U V : Shore n) (C : Shore (n+1))
    (both : 0 < μ.probEvent (InducesTreeOn (P ∪ I))) :
    0 ≤ product hx μ P I U V C both :=
  mul_nonneg (mul_nonneg (mul_nonneg (crossing_nn μ P U) (link_nn μ P I V))
    (exit_nn hx μ _ U both)) (le_max_left _ _)

theorem head_product (hμ : IsMaxEntropyLimit μ) (hp : P.Nonempty) (hi : I.Nonempty)
    (hd : Disjoint I P) (hu : U ⊆ P) (hv : V ⊆ P) (hv' : Disjoint V U)
    (pos : 0 < μ.probEvent (InducesTreeOn P)) (joint : 0 < base μ P I)
    (both : 0 < μ.probEvent (InducesTreeOn (P ∪ I))) (C : Shore (n+1)) :
    (1 - (excess x P + excess x I)/2) *
      (product hx μ P I U V C both + product hx μ P I V U C both) ≤
      expected hx μ (up P) (up I) C (up U) (up V) := by
  have h : splitMean hx (asLaw μ) (fun T i j =>
        branchScore x P I U V C T i j + branchScore x P I V U C T i j) ≤
      expected hx μ (up P) (up I) C (up U) (up V) :=
    (asLaw μ).avg_mono fun T => (rootLaw hx).avg_mono fun i => (rootLaw hx).avg_mono fun j =>
      score_le hp hi hd hu hv hv' C T i j
  refine (mul_le_mul_of_nonneg_right (joint_probability hx μ P I hp hi)
    (add_nonneg (product_nn hx μ P I U V C both) (product_nn hx μ P I V U C both))).trans ?_
  refine le_trans ?_ h
  have h₁ := branch_factor hx μ hμ hp hi hd hu hv pos joint both
  have h₂ := branch_factor hx μ hμ hp hi hd hv hu pos joint both
  unfold splitMean at h₁ h₂ ⊢
  simp only [branchScore,Law.avg_add,Law.avg_smul,product,h₁,h₂,base]
  exact le_of_eq (by ring)

end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.head_product
