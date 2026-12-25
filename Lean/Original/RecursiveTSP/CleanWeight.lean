import RecursiveTSP.TerminalLabels
import RecursiveTSP.CleanChance

/-! A terminal charge restricted to one bundle has a single clean multiplier. -/
noncomputable section
namespace RecursiveTSP.TerminalReference
open TSPGap Finset Retention CleanLabels Exterior Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {μ : TreeDist n (r.restrict x)}
  (links : ∀ h : ↥B.family, Link x r h.val)
  (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)
  {F : Labels n}

theorem clean_label (g : ↥B.family) (T : Labels n) {e : Sym2 (Fin n)} (he : e ∈ g.val) :
    cleanDiscount links laws hx T e = beta * x e * (links g).cleanChance (laws g) hx T := by
  have hm : e ∈ B.marked := mem_biUnion.mpr ⟨g.val,g.property,he⟩
  rw [cleanDiscount,failed_on links laws hx g e he,Acceptance.discount,
    ite_eq_left hm,acceptance,Acceptance.ofPlans_on_bundle hx _ g e he, ← mul_sub]
  rfl

theorem charge_bundle (g : ↥B.family) (h : F ⊆ g.val) (S : Shore n) (T : Labels n) :
    charge links laws hx S F T = if Odd (T ∩ cutEdges S).card then
      beta * (∑ e ∈ F, x e) * (links g).cleanChance (laws g) hx T else 0 := by
  unfold charge
  rw [mul_sum,sum_mul]
  exact if_congr Iff.rfl (sum_congr rfl fun _ he => clean_label links laws hx g T (h he)) rfl

theorem mean_bundle (g : ↥B.family) (h : F ⊆ g.val) (S : Shore n) :
    μ.expect (charge links laws hx S F) = beta * (∑ e ∈ F, x e) *
      μ.expect (fun T => if Odd (T ∩ cutEdges S).card then
        (links g).cleanChance (laws g) hx T else 0) := by
  rw [← μ.expect_mul_left]
  congr 1
  funext T
  rw [charge_bundle links laws hx g h, mul_ite,mul_zero]

end RecursiveTSP.TerminalReference
