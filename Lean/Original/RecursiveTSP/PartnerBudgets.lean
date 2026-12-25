import RecursiveTSP.ImprovedUpper
import RecursiveTSP.PartnerRates

/-! The two budgets for an edge paired with a marked interface. -/
noncomputable section
namespace RecursiveTSP.Retention.Pairing
open Finset TSPGap

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n} {R : Labels n}
    {U V : Shore n}

theorem budget_secondary (p : Pairing x r R) (hx : x ∈ subtourLP n) (hp : p.middleShore)
    (hs : p.S ⊂ U) (hd : Disjoint U V) (hU : full U R) (hV : full V R)
    (hg : p.g ∈ betweenEdges U V) (hm : cutSum x U ≤ 2.003)
    (he : cutSum x p.E ≤ 2.00025) (B : Bundles c x) :
    (∑ a ∈ betweenEdges p.S (U \ p.S), x a) - 1 + (cutSum x U-2)/2 ≤
      (edgeBudget B p.f+3*0.00025)/2 := by
  have h := (sum_le_sum_of_subset_of_nonneg (p.correspondence hp hs.1 hd hU hV hg).1
    (fun e _ _ => hx.1 e)).trans (p.upper hx)
  unfold edgeBudget
  split <;> linarith only [h,he,hm]

theorem budget_primary (p : Pairing x r R) (hx : x ∈ subtourLP n) (hp : p.middleShore)
    (hs : p.S ⊂ U) (hd : Disjoint U V) (hU : full U R) (hV : full V R)
    (hg : p.g ∈ betweenEdges U V) (hm : cutSum x U ≤ 2.00025) (B : Bundles c x)
    (himp : p.f ∈ B.marked → (∑ e ∈ p.labels, x e) ≤ 1+0.00025+0.003/2) :
    (∑ a ∈ betweenEdges p.S (U \ p.S), x a) - 1 + (cutSum x U-2)/2 ≤
      (edgeBudget B p.f+3*0.00025)/2 := by
  have h := sum_le_sum_of_subset_of_nonneg (p.correspondence hp hs.1 hd hU hV hg).1
    (fun e _ _ => hx.1 e)
  unfold edgeBudget
  split
  · linarith only [h,p.upper hx,p.opposite,hm]
  rename_i hn
  linarith only [h,himp (not_not.mp hn),hm]

end RecursiveTSP.Retention.Pairing
