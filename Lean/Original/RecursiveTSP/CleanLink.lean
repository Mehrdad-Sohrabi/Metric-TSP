import RecursiveTSP.Clean
import RecursiveTSP.Link

/-!
# Clean discounts on actual marked labels

Every label belongs to at most one bundle. The failed part is charged to
that label. The rest vanishes against a dual price on either extremal shore.
-/

noncomputable section
namespace RecursiveTSP
open Finset TSPGap Exterior

variable {n : ℕ} {c x y : Sym2 (Fin n) → ℝ} {μ : TreeDist n y}
  {r : RootEdge n} {h : Labels n}

namespace Link
variable (l : Link x r h) (K : BoundaryLaw μ l.data) (hx : x ∈ subtourLP n)

/-- The three tests fail with joint acceptance weight at most p(a+γ+t)/2. -/
theorem failure :
    μ.expect ((K.plan hx).dirty hx l.A l.B l.U l.V) ≤ 0.115 * (0.017+0.003+0.00025)/2 :=
  (K.plan hx).failure_budget hx K.entropy K.inside l.marked l.left l.right rfl

/-- A clean discount is zero when multiplied by either extremal shore's dual
price, since on its support both boundaries have exactly two tree edges. -/
theorem extremal_zero {T : Labels n} (hT : μ.prob T ≠ 0)
    {p : Shore n → ℝ} (hp : CutPacking c (oddVerts T) p)
    (S : Shore n) (hs : S = l.U ∨ S = l.V) :
    p S * ((K.plan hx).chance hx T - (K.plan hx).dirty hx l.A l.B l.U l.V T) = 0 := by
  classical
  by_cases hf : PairPlan.Clean l.A l.B l.U l.V T
  · rw [PairPlan.dirty,ite_eq_left hf,sub_zero]
    by_cases ha : (K.plan hx).chance hx T = 0
    · rw [ha,mul_zero]
    have he := (K.plan hx).clean_even hx hT ha l.sep rfl sdiff_subset sdiff_subset hf
    suffices hzero : p S = 0 by rw [hzero,zero_mul]
    by_contra h
    have ho := odd_cutEdges_inter_of_odd_inter_oddVerts
      (μ.support_spanningTree T hT).1 (hp.odd S h)
    have hc : (cutEdges S ∩ T).card = 2 := hs.elim (fun e => e.symm ▸ he.1) (fun e => e.symm ▸ he.2)
    rw [hc,Nat.odd_iff] at ho
    omega
  simp [PairPlan.dirty,hf]

end Link

namespace CleanLabels
variable {B : Bundles c x} (links : ∀ h : ↥B.family, Link x r h.val)
   (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)

/-- Exterior-pair decisions used in the acceptance system. -/
def plans (h : ↥B.family) := (laws h).plan hx

def acceptance := Acceptance.ofPlans (B := B) hx (plans links laws hx)

private theorem in_bundle (e : Sym2 (Fin n)) (he : e ∈ B.marked) :
    ∃ h : ↥B.family, e ∈ h.val := by
  obtain ⟨h,hh,heh⟩ := mem_biUnion.mp he
  exact ⟨⟨h,hh⟩,heh⟩

/-- The part of the averaged label discount for which a rank test failed. -/
def failedDiscount (T : Labels n) (e : Sym2 (Fin n)) : ℝ :=
  if he : e ∈ B.marked then
    let h := Classical.choose (in_bundle e he)
    let l := links h
    beta * x e * (plans links laws hx h).dirty hx l.A l.B l.U l.V T
  else 0

def cleanDiscount (T : Labels n) (e : Sym2 (Fin n)) : ℝ :=
  (acceptance links laws hx).discount T e - failedDiscount links laws hx T e

theorem failed_on (h : ↥B.family) (e : Sym2 (Fin n)) (he : e ∈ h.val) (T : Labels n) :
    failedDiscount links laws hx T e =
    beta * x e * (plans links laws hx h).dirty hx (links h).A (links h).B
      (links h).U (links h).V T := by
  have hmark : e ∈ B.marked := mem_biUnion.mpr ⟨h.val,h.property,he⟩
  have heq : Classical.choose (in_bundle e hmark) = h := by
    apply Subtype.ext
    by_contra hne
    have hd := B.disjoint (Classical.choose (in_bundle e hmark)).property h.property hne
    exact disjoint_left.mp hd (Classical.choose_spec (in_bundle e hmark)) he
  rw [failedDiscount,dite_eq_left hmark]
  dsimp only
  rw [heq]

theorem split (T : Labels n) (e : Sym2 (Fin n)) :
    failedDiscount links laws hx T e + cleanDiscount links laws hx T e =
    (acceptance links laws hx).discount T e := by
  unfold cleanDiscount
  ring

theorem nonnegative (T : Labels n) (e : Sym2 (Fin n)) :
    0 ≤ failedDiscount links laws hx T e ∧ 0 ≤ cleanDiscount links laws hx T e := by
  by_cases he : e ∈ B.marked
  · obtain ⟨h,hh⟩ := in_bundle e he
    have hn := mul_nonneg beta_pos.le (hx.1 e)
    have hd := (plans links laws hx h).dirty_bounds hx (links h).A (links h).B
      (links h).U (links h).V T
    unfold cleanDiscount
    rw [failed_on links laws hx h e hh, Acceptance.discount,ite_eq_left he,acceptance,
      Acceptance.ofPlans_on_bundle hx _ h e hh]
    exact ⟨mul_nonneg hn hd.1,sub_nonneg.mpr (mul_le_mul_of_nonneg_left hd.2 hn)⟩
  simp [failedDiscount,cleanDiscount,Acceptance.discount,he]

/-- The labelwise bound used in ReferenceTests.failure. -/
theorem failed_mean (e : Sym2 (Fin n)) :
    μ.expect (fun T => failedDiscount links laws hx T e) ≤
      0.115 * (0.017+0.003+0.00025) / 2 * beta * x e := by
  by_cases he : e ∈ B.marked
  · obtain ⟨h,hh⟩ := in_bundle e he
    simp_rw [failed_on links laws hx h e hh]
    rw [μ.expect_mul_left]
    exact (mul_le_mul_of_nonneg_left ((links h).failure (laws h) hx)
      (mul_nonneg beta_pos.le (hx.1 e))).trans_eq (by ring)
  simp only [failedDiscount, dite_eq_right he, μ.expect_const]
  exact mul_nonneg (mul_nonneg (by norm_num) beta_pos.le) (hx.1 e)

/-- Actual clean discounts on a bundle contribute nothing on its two
extremal shores, even when the prices depend on the sampled tree. -/
theorem clean_vanish (h : ↥B.family) (e : Sym2 (Fin n)) (he : e ∈ h.val)
    {T : Labels n} (hT : μ.prob T ≠ 0) {p : Shore n → ℝ}
    (hp : CutPacking c (oddVerts T) p) (S : Shore n) (hs : S = (links h).U ∨ S = (links h).V) :
    p S * cleanDiscount links laws hx T e = 0 := by
  have hmark : e ∈ B.marked := mem_biUnion.mpr ⟨h.val,h.property,he⟩
  rw [cleanDiscount,failed_on links laws hx h e he,Acceptance.discount,ite_eq_left hmark,
    acceptance,Acceptance.ofPlans_on_bundle hx _ h e he, ← mul_sub, mul_left_comm]
  rw [plans,(links h).extremal_zero (laws h) hx hT hp S hs, mul_zero]

end CleanLabels
end RecursiveTSP
