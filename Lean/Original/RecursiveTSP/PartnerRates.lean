import RecursiveTSP.CleanRouting

/-!
# Extreme partners and the five local nonterminal tests

On one side of a reference edge the sets of crossing labels are nested.
A zero on any such set forces a zero on the smallest, and an upper tail
forces the same upper tail on the largest. The bounds are uniform in the
number of partners and do not require independence among tests.
-/
noncomputable section
namespace RecursiveTSP.Retention
open Finset TSPGap Exterior

variable {n : ℕ} {x y c : Sym2 (Fin n) → ℝ} {r : RootEdge n} {F : Labels n}

def missing (F T : Labels n) : Prop := (F ∩ T).card = 0
def multiple (F T : Labels n) : Prop := 2 ≤ (F ∩ T).card

structure PartnerChain (n : ℕ) where
  sets : Finset (Labels n)
  nested : ∀ A ∈ sets, ∀ B ∈ sets, A ⊆ B ∨ B ⊆ A

namespace PartnerChain
variable (C : PartnerChain n)

def miss (T : Labels n) : Prop := ∃ F ∈ C.sets, missing F T
def many (T : Labels n) : Prop := ∃ F ∈ C.sets, multiple F T

theorem nearest (h : C.sets.Nonempty) : ∃ A ∈ C.sets, ∀ F ∈ C.sets, A ⊆ F := by
  obtain ⟨A,hA,hmin⟩ := exists_min_image C.sets card h
  refine ⟨A,hA,fun F hF => (C.nested A hA F hF).elim id (fun hs => ?_)⟩
  exact (eq_of_subset_of_card_le hs (hmin F hF)) ▸ Subset.refl _

theorem farthest (h : C.sets.Nonempty) : ∃ A ∈ C.sets, ∀ F ∈ C.sets, F ⊆ A := by
  obtain ⟨A,hA,hmax⟩ := exists_max_image C.sets card h
  refine ⟨A,hA,fun F hF => (C.nested F hF A hA).elim id (fun hs => ?_)⟩
  exact (eq_of_subset_of_card_le hs (hmax F hF)) ▸ Subset.refl _

theorem zero_mono {A : Labels n} (ha : ∀ F ∈ C.sets, A ⊆ F) {T : Labels n}
    (h : C.miss T) : missing A T := by
  obtain ⟨F,hF,hz⟩ := h
  exact Nat.eq_zero_of_le_zero ((card_le_card (inter_subset_inter_right (ha F hF))).trans_eq hz)

theorem zero_le (μ : TreeDist n y) {z : ℝ} (hz : 0 ≤ z)
    (h : ∀ F ∈ C.sets, μ.probEvent (missing F) ≤ z) : μ.probEvent C.miss ≤ z := by
  by_cases he : C.sets.Nonempty
  · obtain ⟨A,hA,hmin⟩ := C.nearest he
    exact (μ.probEvent_mono (fun _ => C.zero_mono hmin)).trans (h A hA)
  simpa [TreeDist.probEvent_eq_sum,miss,not_nonempty_iff_eq_empty.mp he] using hz

theorem two_le (μ : TreeDist n y) {z : ℝ} (hz : 0 ≤ z)
    (h : ∀ F ∈ C.sets, μ.probEvent (multiple F) ≤ z) : μ.probEvent C.many ≤ z := by
  by_cases he : C.sets.Nonempty
  · obtain ⟨A,hA,hmax⟩ := C.farthest he
    refine le_trans (μ.probEvent_mono ?_) (h A hA)
    rintro T ⟨F,hF,h₂⟩
    exact h₂.trans (card_le_card (inter_subset_inter_right (hmax F hF)))
  simpa [TreeDist.probEvent_eq_sum,many,not_nonempty_iff_eq_empty.mp he] using hz

end PartnerChain

/-- A set of labels containing an interface of specified excess. -/
def ZeroWitness (x : Sym2 (Fin n) → ℝ) (r : RootEdge n) (F : Labels n) (a : ℝ) : Prop :=
  ∃ S D, SplitWitness r S D ∧ interface D S ⊆ F ∧ cutSum x D ≤ 2 + a

theorem ZeroWitness.bound {a : ℝ} (h : ZeroWitness x r F a)
    (hx : x ∈ subtourLP n) (μ : TreeDist n (r.restrict x)) :
    μ.probEvent (missing F) ≤ a/2 := by
  obtain ⟨S,D,hw,hin,hm⟩ := h
  exact (hw.zero hx μ hin).trans (by linarith only [hm])

/-- The partner on the opposite side supplies a second, disjoint witness.
The two witnesses jointly satisfy the small-cut excess budget. -/
def PartnerWitness (x : Sym2 (Fin n) → ℝ) (r : RootEdge n) (F : Labels n) : Prop :=
  ∃ S D D', SplitWitness r S D ∧ SplitWitness r S D' ∧
    interface D S ⊆ F ∧ F ⊆ cutEdges S ∧ Disjoint F (interface D' S) ∧
    cutSum x S ≤ 2.00025 ∧ cutSum x D ≤ 2.017 ∧
    (cutSum x D-2) + (cutSum x D'-2) ≤ 0.017+0.00025

theorem PartnerWitness.zero (h : PartnerWitness x r F) : ZeroWitness x r F 0.017 := by
  obtain ⟨S,D,_,hw,_,hin,_,_,_,hm,_⟩ := h
  exact ⟨S,D,hw,hin,by linarith only [hm]⟩

theorem PartnerWitness.two (h : PartnerWitness x r F) (hx : x ∈ subtourLP n)
    (μ : TreeDist n (r.restrict x)) :
    μ.probEvent (multiple F) ≤ (0.017+3*0.00025)/2 := by
  obtain ⟨S,D,D',hw,hw',hin,hout,hd,hs,_,hm⟩ := h
  exact (paired_upper hw hw' hx μ hin hout hd).trans (by linarith only [hs,hm])

/-- If both nearest witnesses have large excess they contain the same
marked bundle. That shared interface can be tested once. -/
structure ResidualTests (x : Sym2 (Fin n) → ℝ) (r : RootEdge n) where
  left : PartnerChain n
  right : PartnerChain n
  onLeft : ∀ F ∈ left.sets, PartnerWitness x r F
  onRight : ∀ G ∈ right.sets, PartnerWitness x r G
  common : ∀ F ∈ left.sets, ∀ G ∈ right.sets,
    ZeroWitness x r F 0.003 ∨ ZeroWitness x r G 0.003 ∨ ZeroWitness x r (F ∩ G) 0.017

namespace ResidualTests
variable (d : ResidualTests x r)

def fail (T : Labels n) : Prop :=
  (d.left.miss T ∨ d.right.miss T) ∨ (d.left.many T ∨ d.right.many T)

theorem zero_le (hx : x ∈ subtourLP n) (μ : TreeDist n (r.restrict x)) :
    μ.probEvent (fun T => d.left.miss T ∨ d.right.miss T) ≤ (0.017+0.003)/2 := by
  have hl := d.left.zero_le μ (by norm_num : (0:ℝ) ≤ 0.017/2)
    (fun F hF => (d.onLeft F hF).zero.bound hx μ)
  have hr := d.right.zero_le μ (by norm_num : (0:ℝ) ≤ 0.017/2)
    (fun F hF => (d.onRight F hF).zero.bound hx μ)
  have hu := μ.probEvent_or_le d.left.miss d.right.miss
  by_cases h₁ : d.left.sets.Nonempty
  · by_cases h₂ : d.right.sets.Nonempty
    · obtain ⟨F,hF,hmin⟩ := d.left.nearest h₁
      obtain ⟨G,hG,hmin'⟩ := d.right.nearest h₂
      rcases d.common F hF G hG with h | h | h
      · have hsmall := (μ.probEvent_mono (fun _ => d.left.zero_mono hmin)).trans (h.bound hx μ)
        linarith only [hr,hu,hsmall]
      · have hsmall := (μ.probEvent_mono (fun _ => d.right.zero_mono hmin')).trans (h.bound hx μ)
        linarith only [hl,hu,hsmall]
      refine le_trans (μ.probEvent_mono ?_) ((h.bound hx μ).trans (by norm_num))
      rintro T (hT | hT)
      · exact d.left.zero_mono (fun A hA => inter_subset_left.trans (hmin A hA)) hT
      exact d.right.zero_mono (fun A hA => inter_subset_right.trans (hmin' A hA)) hT
    have hzero := d.right.zero_le μ (le_refl (0:ℝ))
      (fun F hF => (h₂ ⟨F,hF⟩).elim)
    linarith only [hl,hu,hzero]
  have hzero := d.left.zero_le μ (le_refl (0:ℝ))
    (fun F hF => (h₁ ⟨F,hF⟩).elim)
  linarith only [hr,hu,hzero]

theorem fail_le (hx : x ∈ subtourLP n) (μ : TreeDist n (r.restrict x)) :
    μ.probEvent d.fail ≤ rate 0 := by
  have hl := d.left.two_le μ (by norm_num : (0:ℝ) ≤ (0.017+3*0.00025)/2)
    (fun F hF => (d.onLeft F hF).two hx μ)
  have hr := d.right.two_le μ (by norm_num : (0:ℝ) ≤ (0.017+3*0.00025)/2)
    (fun F hF => (d.onRight F hF).two hx μ)
  refine (μ.probEvent_or_le _ _).trans (add_le_add (d.zero_le hx μ)
    ((μ.probEvent_or_le _ _).trans (add_le_add hl hr)) |>.trans ?_)
  norm_num [rate]

end ResidualTests

/-- A partner class for a zero test on the second interface. -/
structure ZeroChain (x : Sym2 (Fin n) → ℝ) (r : RootEdge n) extends PartnerChain n where
  small : ∀ F ∈ sets, ZeroWitness x r F 0.00025

/-- For a nonextreme partner in both directions, (27) supplies the two
bounds, one from each direction. -/
structure InnerChain (x : Sym2 (Fin n) → ℝ) (r : RootEdge n) extends ZeroChain x r where
  offDiag : ∀ F ∈ sets, F ⊆ edgeFinset n
  mass : ∀ F ∈ sets, (∑ e ∈ F, x e) ≤ 1 + 1.5*0.00025

theorem ZeroChain.bound (C : ZeroChain x r) (hx : x ∈ subtourLP n)
    (μ : TreeDist n (r.restrict x)) : μ.probEvent C.miss ≤ 0.00025/2 :=
  C.zero_le μ (by norm_num) (fun F hF => (C.small F hF).bound hx μ)

theorem InnerChain.bound (C : InnerChain x r) (hx : x ∈ subtourLP n)
    (μ : TreeDist n (r.restrict x)) : μ.probEvent C.many ≤ 2*0.00025 := by
  apply C.two_le μ (by norm_num)
  intro F hF
  refine (double_le hx μ (C.offDiag F hF)).trans ?_
  have hz := (C.small F hF).bound hx μ
  unfold missing at hz
  linarith only [C.mass F hF,hz]

/-- One farthest partner, possibly absent. The set of links between A
and B is the internal test in (25). The parameter q is γ or a. -/
inductive FarTest (x : Sym2 (Fin n) → ℝ) (μ : TreeDist n y) (q : ℝ) where
  | absent
  | present (p : PairPlan μ x) (A B : Shore n)
      (inside : ∀ e ∈ internalEdges p.shore, y e = x e)
      (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B)
      (hs : A ∪ B ⊆ p.shore)
      (mass : (∑ e ∈ betweenEdges A B, x e) - 1 + (cutSum x (A ∪ B)-2)/2 ≤
        (q + 3*0.00025)/2)

namespace FarTest
variable {q : ℝ} {μ : TreeDist n y} (d : FarTest x μ q)

def weight (hx : x ∈ subtourLP n) (T : Labels n) : ℝ :=
  match d with
  | .absent => 0
  | .present p A B _ _ _ _ _ _ =>
    if 2 ≤ (betweenEdges A B ∩ T).card then p.chance hx T else 0

theorem nonnegative (hx : x ∈ subtourLP n) (T : Labels n) : 0 ≤ d.weight hx T := by
  cases d with
  | absent => exact le_rfl
  | present p _ _ _ _ _ _ _ _ => exact ite_nonneg (p.chance_bounds hx T).1 le_rfl

theorem bound (hx : x ∈ subtourLP n) (hμ : IsMaxEntropyLimit μ) (hq : 0 ≤ q) :
    μ.expect (d.weight hx) ≤ 0.115*((q+3*0.00025)/2) := by
  cases d with
  | absent =>
    change μ.expect (fun _ => 0) ≤ _
    rw [μ.expect_const]
    linarith
  | present p A B hm ha hb hd hs hu =>
    exact (p.accepted_crossing_tail hx hμ hm ha hb hd hs).trans
      (mul_le_mul_of_nonneg_left hu (by norm_num))

end FarTest

def edgeBudget (B : Bundles c x) (e : Sym2 (Fin n)) : ℝ :=
  if e ∉ B.marked then 0.017 else 0.003

/-- Test families determined by the reference outcome and one of its edges.
Each component only needs cut masses, inclusions, and nesting. -/
structure PartnerTests (B : Bundles c x) (r : RootEdge n) (μ : TreeDist n (r.restrict x))
    (e : Sym2 (Fin n)) where
  residual : ResidualTests x r
  zeroLeft : ZeroChain x r
  zeroRight : ZeroChain x r
  farLeft : FarTest x μ (edgeBudget B e)
  farRight : FarTest x μ (edgeBudget B e)
  reverseLeft : FarTest x μ 0.003
  reverseRight : FarTest x μ 0.003
  innerLeft : InnerChain x r
  innerRight : InnerChain x r

namespace PartnerTests
variable {B : Bundles c x} {μ : TreeDist n (r.restrict x)}
    {e : Sym2 (Fin n)} (d : PartnerTests B r μ e)

open Classical in
def event (hx : x ∈ subtourLP n) (i : Fin 5) (T : Labels n) : ℝ :=
  if i = 0 then if d.residual.fail T then 1 else 0
  else if i = 1 then if d.zeroLeft.miss T ∨ d.zeroRight.miss T then 1 else 0
  else if i = 2 then d.farLeft.weight hx T + d.farRight.weight hx T
  else if i = 3 then d.reverseLeft.weight hx T + d.reverseRight.weight hx T
  else if d.innerLeft.many T ∨ d.innerRight.many T then 1 else 0

theorem event_nn (hx : x ∈ subtourLP n) (i : Fin 5) (T : Labels n) :
    0 ≤ d.event hx i T := by
  classical
  unfold event
  split
  · exact ite_nonneg zero_le_one le_rfl
  split
  · exact ite_nonneg zero_le_one le_rfl
  split
  · exact add_nonneg (d.farLeft.nonnegative hx T) (d.farRight.nonnegative hx T)
  split
  · exact add_nonneg (d.reverseLeft.nonnegative hx T) (d.reverseRight.nonnegative hx T)
  exact ite_nonneg zero_le_one le_rfl

theorem localRate (hx : x ∈ subtourLP n) (hμ : IsMaxEntropyLimit μ) (i : Fin 5) :
    μ.expect (fun T => d.event hx i T) ≤ rate i + (if e ∉ B.marked then extra i else 0) := by
  classical
  have hq : 0 ≤ edgeBudget B e := by unfold edgeBudget; split <;> norm_num
  fin_cases i
  · simpa [event,extra,μ.expect_indicator] using d.residual.fail_le hx μ
  · have h := (μ.probEvent_or_le d.zeroLeft.miss d.zeroRight.miss).trans
      (add_le_add (d.zeroLeft.bound hx μ) (d.zeroRight.bound hx μ))
    simp [event,extra,rate,avg_indicator]
    linarith only [h]
  · have h := add_le_add (d.farLeft.bound hx hμ hq) (d.farRight.bound hx hμ hq)
    simp [event,extra,rate,μ.expect_add]
    by_cases he : e ∈ B.marked <;> simp [edgeBudget,he] at h ⊢ <;>
      linarith only [h]
  · have h := add_le_add (d.reverseLeft.bound hx hμ (by norm_num))
      (d.reverseRight.bound hx hμ (by norm_num))
    simp [event,extra,rate,μ.expect_add]
    linarith only [h]
  · have h := (μ.probEvent_or_le d.innerLeft.many d.innerRight.many).trans
      (add_le_add (d.innerLeft.bound hx μ) (d.innerRight.bound hx μ))
    simp [event,extra,rate,avg_indicator]
    linarith only [h]

end PartnerTests
end RecursiveTSP.Retention
