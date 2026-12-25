import RecursiveTSP.Bundles
import RecursiveTSP.Coins
import TSPGap.Fact28Functional

/-!
# From an exterior-pair test to a discount on marked labels

The two sides of a test consist of allowed labels. An eligible tree has
exactly one label from each side and no other boundary label. For each
positive-demand rectangle the proof uses a spectral description of the
conditional boundary law. The acceptance coin depends only on the two
labels after the connectivity test.
-/

noncomputable section
namespace RecursiveTSP
open Finset TSPGap
variable {n : ℕ} {c x y : Sym2 (Fin n) → ℝ} {μ : TreeDist n y}

namespace Exterior

/-- Data needed from the conditional boundary law. Here g is the excess
after contracting the shore, w is the squared mass of the forced vector on
the lighter side, p lists the remaining eigenvalues, and a lists their
contributions to the lighter side. -/
structure Spectrum (d mass : ℝ) where
  k : ℕ
  p : Fin k → ℝ
  a : Fin k → ℝ
  g : ℝ
  w : ℝ
  conn : ℝ
  miss : ℝ
  excess : 0 ≤ g ∧ g ≤ 0.02
  light : 0 ≤ w ∧ w ≤ 1/2
  connected : 0.99 ≤ conn
  absence : d ≤ miss
  color : ∀ i, 0 ≤ a i ∧ a i ≤ p i
  eig : ∀ i, p i ≤ 1
  side : d+g ≤ w+(∑ i, a i)
  lower : d+g ≤ ∑ i, p i
  upper : (∑ i, p i) ≤ 1+g
  pair : conn*miss*(w*sole univ p p+(1-2*w)*sole univ p a) ≤ mass

/-- An exterior-pair test after the excluded labels have been removed
from each side. -/
structure PairTest (n : ℕ) where
  shore : Finset (Fin n)
  left : Labels n
  right : Labels n
  sep : Disjoint left right
  subset : left ∪ right ⊆ cutEdges shore

namespace PairTest
variable (P : PairTest n)

def eligible (i : ↥P.left) (j : ↥P.right) (T : Labels n) : Prop :=
  InducesTree P.shore T ∧ T ∩ cutEdges P.shore = {i.val,j.val}

theorem unique {i i' : ↥P.left} {j j' : ↥P.right} {T : Labels n}
    (h : P.eligible i j T) (h' : P.eligible i' j' T) :
    i = i' ∧ j = j' := by
  have heq := h.2.symm.trans h'.2
  have hi : i.val ∈ ({i'.val,j'.val} : Labels n) := by rw [← heq]; simp
  have hj : j.val ∈ ({i'.val,j'.val} : Labels n) := by rw [← heq]; simp
  simp only [mem_insert,mem_singleton] at hi hj
  constructor
  · refine Subtype.ext (hi.resolve_right ?_)
    exact fun he => disjoint_left.mp P.sep i.property (he.symm ▸ j'.property)
  · refine Subtype.ext (hj.resolve_left ?_)
    exact fun he => disjoint_left.mp P.sep i'.property (he ▸ j.property)

/-- Joint probabilities before thinning, including the connectivity test. -/
def cell (μ : TreeDist n y) (i : ↥P.left) (j : ↥P.right) : ℝ :=
  μ.probEvent (P.eligible i j)

def onTree (a : ↥P.left → ↥P.right → ℝ) (T : Labels n) : ℝ := by
  classical
  exact ∑ i, ∑ j, if P.eligible i j T then a i j else 0

theorem onTree_of_eligible (a : ↥P.left → ↥P.right → ℝ)
    {i : ↥P.left} {j : ↥P.right} {T : Labels n} (h : P.eligible i j T) :
    P.onTree a T = a i j := by
  classical
  unfold onTree
  rw [sum_eq_single_of_mem i (mem_univ _)
    (fun i' _ hi => sum_eq_zero fun j' _ => ite_eq_right fun h' => hi (P.unique h' h).1),
    sum_eq_single_of_mem j (mem_univ _)
      (fun j' _ hj => ite_eq_right fun h' => hj (P.unique h' h).2), ite_eq_left h]

theorem onTree_of_ineligible (a : ↥P.left → ↥P.right → ℝ)
    {T : Labels n} (h : ¬∃ i j, P.eligible i j T) : P.onTree a T = 0 := by
  classical
  exact sum_eq_zero fun i _ => sum_eq_zero fun j _ =>
    ite_eq_right fun h' => h ⟨i,j,h'⟩

theorem bounds (a : ↥P.left → ↥P.right → ℝ)
    (ha : ∀ i j, a i j ∈ Set.Icc (0:ℝ) 1) (T : Labels n) :
    P.onTree a T ∈ Set.Icc (0:ℝ) 1 := by
  by_cases h : ∃ i j, P.eligible i j T
  · obtain ⟨i,j,h⟩ := h
    rw [P.onTree_of_eligible a h]
    exact ha i j
  · rw [P.onTree_of_ineligible a h]
    exact ⟨le_rfl, zero_le_one⟩

private theorem expect_sum_all (μ : TreeDist n y) {I : Type} [Fintype I]
    (f : I → Labels n → ℝ) :
    μ.expect (fun T => ∑ i, f i T) = ∑ i, μ.expect (f i) := by
  unfold TreeDist.expect
  simp_rw [mul_sum]
  exact sum_comm

theorem expectation (μ : TreeDist n y) (a : ↥P.left → ↥P.right → ℝ) :
    μ.expect (P.onTree a) = ∑ i, ∑ j, P.cell μ i j * a i j := by
  classical
  unfold onTree
  rw [expect_sum_all μ (fun i T => ∑ j, if P.eligible i j T then a i j else 0)]
  refine sum_congr rfl fun i _ => ?_
  rw [expect_sum_all μ (fun j T => if P.eligible i j T then a i j else 0)]
  refine sum_congr rfl fun j _ => ?_
  rw [μ.expect_indicator (P.eligible i j), mul_comm]
  rfl

open Classical in
/-- A conditional acceptance probability restricted to an individual
cell has exactly the thinned mass there. -/
theorem cell_expectation (μ : TreeDist n y) (a : ↥P.left → ↥P.right → ℝ)
    (i : ↥P.left) (j : ↥P.right) :
    μ.expect (fun T => if P.eligible i j T then P.onTree a T else 0) =
      P.cell μ i j * a i j := by
  classical
  have h : (fun T => if P.eligible i j T then P.onTree a T else 0) =
      (fun T => if P.eligible i j T then a i j else 0) := by
    funext T
    by_cases h : P.eligible i j T
    · simp [h,P.onTree_of_eligible a h]
    · simp [h]
  rw [h,μ.expect_indicator,mul_comm]
  rfl

end PairTest

/-- The boundary distributions for every relevant cut of the network. -/
structure PairPlan (μ : TreeDist n y) (x : Sym2 (Fin n) → ℝ) extends PairTest n where
  spectrum : ∀ (S : Finset ↥left) (T : Finset ↥right),
    let d := 1-outside (fun i => x i.val) (fun j => x j.val) S T-0.02075
    0 < target d → Nonempty (Spectrum d (∑ i ∈ S, ∑ j ∈ T, toPairTest.cell μ i j))

namespace PairPlan
variable (P : PairPlan μ x) (hx : x ∈ subtourLP n)

include hx in
theorem exists_accept :
    ∃ a, Acceptance (P.toPairTest.cell μ) (fun i => x i.val) (fun j => x j.val) a := by
  have hJ : ∀ i j, 0 ≤ P.toPairTest.cell μ i j := by
    intro i j
    unfold PairTest.cell TreeDist.probEvent
    exact sum_nonneg fun T _ => μ.prob_nonneg T
  refine acceptance_of_coins hJ (fun i => hx.1 _)
    (fun j => hx.1 _) ?_
  intro S T d ht
  obtain ⟨h⟩ := P.spectrum S T ht
  have hd : 0 ≤ d := by unfold target at ht; linarith
  have he : 0 ≤ outside (fun i => x i.val) (fun j => x j.val) S T :=
    add_nonneg (sum_nonneg fun i _ => hx.1 _) (sum_nonneg fun j _ => hx.1 _)
  have hz : d+h.g ≤ 1 := by unfold d; linarith only [he,h.excess.2]
  exact coinEstimate_of_spectrum hd hz h.excess.1 h.excess.2 h.light.1 h.light.2
    h.connected h.absence (fun i _ => (h.color i).1) (fun i _ => (h.color i).2)
    (fun i _ => h.eig i) h.side h.lower h.upper h.pair

def rate (hx : x ∈ subtourLP n) := Classical.choose (P.exists_accept hx)

theorem rate_spec (hx : x ∈ subtourLP n) :
    Acceptance (P.toPairTest.cell μ) (fun i => x i.val) (fun j => x j.val) (P.rate hx) :=
  Classical.choose_spec (P.exists_accept hx)

def chance (hx : x ∈ subtourLP n) : Labels n → ℝ :=
  P.toPairTest.onTree (P.rate hx)

theorem chance_bounds (hx : x ∈ subtourLP n) (T : Labels n) :
    0 ≤ P.chance hx T ∧ P.chance hx T ≤ 1 :=
  P.toPairTest.bounds _ (P.rate_spec hx).prob T

theorem chance_mean (hx : x ∈ subtourLP n) :
    μ.expect (P.chance hx) = 0.115 :=
  (P.toPairTest.expectation μ _).trans (P.rate_spec hx).total

theorem supported (hx : x ∈ subtourLP n) {T : Labels n} (h : P.chance hx T ≠ 0) :
    ∃ i j, P.eligible i j T := by
  by_contra h'
  exact h (P.toPairTest.onTree_of_ineligible _ h')

private theorem masked (hx : x ∈ subtourLP n) (e : Sym2 (Fin n))
    (b : ↥P.left → ↥P.right → Prop) [∀ i j, Decidable (b i j)]
    (hm : ∀ i j T, P.eligible i j T → (e ∈ T ↔ b i j)) :
    μ.expect (fun T => if e ∈ T then P.chance hx T else 0) =
      ∑ i, ∑ j, P.cell μ i j * (if b i j then P.rate hx i j else 0) := by
  let f := fun i j => if b i j then P.rate hx i j else 0
  refine Eq.trans ?_ (P.toPairTest.expectation μ f)
  congr 1
  funext T
  unfold chance
  by_cases h : ∃ i j, P.eligible i j T
  · obtain ⟨i,j,h⟩ := h
    rw [P.toPairTest.onTree_of_eligible _ h, P.toPairTest.onTree_of_eligible f h]
    simp only [f,hm i j T h]
  · rw [P.toPairTest.onTree_of_ineligible _ h, P.toPairTest.onTree_of_ineligible f h]
    simp

/-- The conditional law of each accepted left label is dominated by
1.23 times its original LP mass. -/
theorem left_bound (hx : x ∈ subtourLP n) (e : ↥P.left) :
    μ.expect (fun T => if e.val ∈ T then P.chance hx T else 0) / 0.115 ≤
      1.23 * x e.val := by
  have hm : ∀ i j T, P.eligible i j T → (e.val ∈ T ↔ i = e) := by
    intro i j T h
    have hs : e.val ∈ cutEdges P.shore := P.subset (mem_union_left _ e.property)
    have hne : e.val ≠ j.val :=
      fun he => disjoint_left.mp P.sep e.property (he.symm ▸ j.property)
    have heq : e.val ∈ T ↔ e.val ∈ T ∩ cutEdges P.shore := by simp [hs]
    rw [heq, h.2]
    simp only [mem_insert,mem_singleton,hne,or_false]
    exact ⟨fun h' => Subtype.ext h'.symm, fun h' => by rw [h']⟩
  rw [P.masked hx e.val (fun i _ => i = e) hm,
    sum_eq_single_of_mem e (mem_univ _)
      (fun i _ hi => sum_eq_zero fun j _ => by simp [hi])]
  simp only
  exact (P.rate_spec hx).row e

/-- The corresponding conditional domination on the right. -/
theorem right_bound (hx : x ∈ subtourLP n) (e : ↥P.right) :
    μ.expect (fun T => if e.val ∈ T then P.chance hx T else 0) / 0.115 ≤
      1.23 * x e.val := by
  have hm : ∀ i j T, P.eligible i j T → (e.val ∈ T ↔ j = e) := by
    intro i j T h
    have hs : e.val ∈ cutEdges P.shore := P.subset (mem_union_right _ e.property)
    have hne : e.val ≠ i.val :=
      fun he => disjoint_left.mp P.sep i.property (he ▸ e.property)
    have heq : e.val ∈ T ↔ e.val ∈ T ∩ cutEdges P.shore := by simp [hs]
    rw [heq, h.2]
    simp only [mem_insert,mem_singleton,hne,false_or]
    exact ⟨fun h' => Subtype.ext h'.symm, fun h' => by rw [h']⟩
  rw [P.masked hx e.val (fun _ j => j = e) hm, sum_comm,
    sum_eq_single_of_mem e (mem_univ _)
      (fun j _ hj => sum_eq_zero fun i _ => by simp [hj])]
  simp only
  exact (P.rate_spec hx).col e

private def boundaryRate (hx : x ∈ subtourLP n) (T : Labels n) : ℝ :=
  ∑ i : ↥P.left, ∑ j : ↥P.right,
    if T ∩ cutEdges P.shore = {i.val,j.val} then P.rate hx i j else 0

private theorem boundaryRate_outside (hx : x ∈ subtourLP n) :
    OutsideFunctionDetermined P.shore (P.boundaryRate hx) := by
  intro T U h
  have he (W : Labels n) :
      W ∩ cutEdges P.shore = outsidePart P.shore W ∩ cutEdges P.shore := by
    ext e
    rw [mem_inter,mem_inter,mem_outsidePart]
    refine ⟨fun he => ⟨⟨he.1, ?_⟩,he.2⟩, fun he => ⟨he.1.1,he.2⟩⟩
    have hu := (mem_filter.mp he.2).2
    obtain ⟨v,_,w,hw,rfl⟩ := hu
    exact fun h' => mem_compl.mp hw (h' w (by simp))
  have hcut := (he T).trans ((congrArg (fun F => F ∩ cutEdges P.shore) h).trans (he U).symm)
  unfold boundaryRate
  rw [hcut]

private theorem boundaryRate_int (hx : x ∈ subtourLP n) (f : Labels n → ℝ) :
    eventInt μ.prob (InducesTreeOn P.shore) (fun T => f T * P.boundaryRate hx T) =
    μ.expect (fun T => f T * P.chance hx T) := by
  unfold eventInt TreeDist.expect
  refine sum_congr rfl fun T _ => ?_
  dsimp only
  by_cases ht : μ.prob T = 0
  · simp [ht]
  have hs := μ.support_spanningTree T ht
  by_cases hi : InducesTree P.shore T
  · rw [ite_eq_left (show InducesTreeOn P.shore T from ⟨hs,hi⟩)]
    have he : P.chance hx T = P.boundaryRate hx T := by
      simp only [chance,PairTest.onTree,PairTest.eligible,hi,true_and,boundaryRate]
    rw [he]
  · have he : P.chance hx T = 0 := by
      by_contra h
      obtain ⟨i,j,hij⟩ := P.supported hx h
      exact hi hij.1
    rw [ite_eq_right (show ¬InducesTreeOn P.shore T from fun h => hi h.2),he,mul_zero,mul_zero]

/-- Under the maximum-entropy law the interior retains its distribution
conditioned on connectivity, independently of the accepted exterior pair.
This version permits an arbitrary real-valued interior statistic and an
arbitrary real-valued exterior statistic. -/
theorem accepted_independence (hx : x ∈ subtourLP n) (hμ : IsMaxEntropyLimit μ)
    {f b : Labels n → ℝ} (hf : InsideFunctionDetermined P.shore f)
    (hb : OutsideFunctionDetermined P.shore b) :
    μ.expect (fun T => (f T * b T) * P.chance hx T) *
      μ.probEvent (InducesTreeOn P.shore) =
      eventInt μ.prob (InducesTreeOn P.shore) f * μ.expect (fun T => b T * P.chance hx T) := by
  have ho : OutsideFunctionDetermined P.shore (fun T => b T * P.boundaryRate hx T) :=
    fun T U h => congrArg₂ (· * ·) (hb T U h) (P.boundaryRate_outside hx T U h)
  have he := hμ.treeCondIndep.functional P.shore hf ho
  rw [← P.boundaryRate_int hx (fun T => f T*b T), ← P.boundaryRate_int hx b,
    probEvent_eq_eventMass, ← eventInt_one]
  simp only [mul_assoc]
  exact he

theorem accepted_interior (hx : x ∈ subtourLP n) (hμ : IsMaxEntropyLimit μ)
    {f : Labels n → ℝ} (hf : InsideFunctionDetermined P.shore f) :
    μ.expect (fun T => f T * P.chance hx T) * μ.probEvent (InducesTreeOn P.shore) =
      eventInt μ.prob (InducesTreeOn P.shore) f * 0.115 := by
  have he := P.accepted_independence hx hμ hf
    (show OutsideFunctionDetermined P.shore (fun _ => 1) from fun _ _ _ => rfl)
  simp only [mul_one,one_mul] at he
  rw [P.chance_mean hx] at he
  exact he

end PairPlan
end Exterior

namespace Acceptance

variable {B : Bundles c x}

private theorem exists_bundle (e : Sym2 (Fin n)) (he : e ∈ B.marked) :
    ∃ h : ↥B.family, e ∈ h.val := by
  obtain ⟨h,hh,he'⟩ := mem_biUnion.mp he
  exact ⟨⟨h,hh⟩,he'⟩

/-- Simultaneously install one acceptance coin per marked bundle. -/
def ofPlans (hx : x ∈ subtourLP n) (plan : ↥B.family → Exterior.PairPlan μ x) :
    Acceptance μ B where
  prob T e := if he : e ∈ B.marked then
    (plan (Classical.choose (exists_bundle e he))).chance hx T else 0
  bounds T e := by
    split
    · exact Exterior.PairPlan.chance_bounds _ _ _
    · exact ⟨le_rfl,zero_le_one⟩
  mean e he := by
    simp only [dite_eq_left he]
    exact Exterior.PairPlan.chance_mean _ _

theorem ofPlans_on_bundle (hx : x ∈ subtourLP n) (plan : ↥B.family → Exterior.PairPlan μ x)
    (h : ↥B.family) (e : Sym2 (Fin n)) (he : e ∈ h.val) (T : Labels n) :
    (ofPlans hx plan).prob T e = (plan h).chance hx T := by
  have he' : e ∈ B.marked := mem_biUnion.mpr ⟨h.val,h.property,he⟩
  have hsame : Classical.choose (exists_bundle e he') = h := by
    apply Subtype.ext
    by_contra hne
    have hd := B.disjoint (Classical.choose (exists_bundle e he')).property h.property hne
    exact disjoint_left.mp hd (Classical.choose_spec (exists_bundle e he')) he
  simp [ofPlans,he',hsame]

end Acceptance
end RecursiveTSP
