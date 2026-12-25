import Reservations.Fiber

/-!
# Exact separation for the regional exterior saving

Under the ideal law the expectation of the regional saving equals
the probability of an internal tree times a double expectation.
The inner tree fixes all the scores. An independent conditioned
draw and both root choices then supply all exterior counts.
-/
noncomputable section
namespace Reservations.Exterior.Trees
open Finset TSPGap RecursiveTSP.Pricing Exchange
open Reservations.Exterior.Trees.Count
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P : Shore n} {lam : ℝ}

theorem condition_weight {y : Vec n} (μ : TreeDist n y)
    (hp : 0 < μ.probEvent (InducesTreeOn P)) (f : Sample n → ℝ) :
    (asLaw μ).avg (fun T => if InducesTreeOn P T.val then f T else 0) =
      μ.probEvent (InducesTreeOn P) * (onRegion μ P hp).avg f := by
  rw [Law.avg,Law.avg,mul_sum]
  apply sum_congr rfl
  intro T _
  by_cases h : InducesTreeOn P T.val
  · simp only [onRegion,h,ite_true,mul_one]
    field_simp
  · simp [onRegion,h]

namespace RegionList
variable (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (hl : 0 ≤ lam)
    (δ : ℝ)

def fixed (Q : Shore (n+1)) (S : Sample n) (z : Triple n) :=
  if total (cutEdges Q) z ≤ 21 then
    L.integrand S hx hl δ Q (fun U => total (outer Q U) z)
  else 0

theorem fixed_out (hD : P.image Fin.castSucc ∈ D)
    {S T : Sample n} (ho : outsidePart P S.val = outsidePart P T.val)
    (R : Sample n) (i j : RootLabel n) :
    L.fixed hx hl δ (P.image Fin.castSucc) R ((S,i),j) =
    L.fixed hx hl δ (P.image Fin.castSucc) R ((T,i),j) := by
  let Q := P.image Fin.castSucc
  let N := fun T U => Exchange.count (sampled T i j) (outer Q U)
  have hn (U) (hu : U ∈ L.children Q) : N S U = N T U :=
    outside_count ho i j (outer_in_cut (L.child_sub hD hu))
  have hz := integrated_agree (N := N S) (N' := N T) (P := Q)
    x 0 (mergeLabels D) L.children (L.full9 R) (L.full9 R) _ _ ∅ rfl rfl hn
  have ha := integrated_agree (N := N S) (N' := N T) (P := Q)
    x lam (mergeLabels D) L.children (L.fullA R hx hl) (L.fullB R hx hl) _ _ D rfl rfl hn
  have he : L.integrand R hx hl δ Q (N S) = L.integrand R hx hl δ Q (N T) := by
    unfold integrand v7 v9
    rw [hz,ha]
  change (if Exchange.count (sampled S i j) (cutEdges Q) ≤ 21 then
    L.integrand R hx hl δ Q (N S) else 0) = _
  rw [he,outside_count ho i j (Subset.refl (cutEdges Q))]
  rfl

theorem fixed_in {S T : Sample n} (hi : insidePart P S.val = insidePart P T.val)
    (z : Triple n) :
    L.fixed hx hl δ (P.image Fin.castSucc) S z = L.fixed hx hl δ (P.image Fin.castSucc) T z := by
  unfold fixed
  rw [L.only_inside hx hl hi δ]

theorem fixed_weight (μ : TreeDist n (internal x))
    (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    splitMean hx (asLaw μ) (fun T i j => L.localSaving T i j hx hl δ (P.image Fin.castSucc)) =
    μ.probEvent (InducesTreeOn P) * splitMean hx (onRegion μ P hp)
      (fun T i j => L.fixed hx hl δ (P.image Fin.castSucc) T ((T,i),j)) := by
  let q := rootLaw hx
  let Q := P.image Fin.castSucc
  let f := fun T => q.avg (fun i => q.avg (fun j => L.fixed hx hl δ Q T ((T,i),j)))
  change (asLaw μ).avg (fun T => q.avg (fun i =>
    q.avg (fun j => L.localSaving T i j hx hl δ Q))) =
    μ.probEvent (InducesTreeOn P) * (onRegion μ P hp).avg f
  rw [← condition_weight]
  apply congrArg (asLaw μ).avg
  funext T
  have eq (i : RootLabel n) : InducesTreeOn Q (firstAttachment T i) ↔
      InducesTreeOn P T.val := by
    unfold Q
    rw [inducesTreeOn_iff_card (attached_tree T i),attached_count,
      card_image_of_injective P (Fin.castSucc_injective n),
      inducesTreeOn_iff_card (mem_treeFamily.mp T.property)]
  by_cases ht : InducesTreeOn P T.val
  · rw [ite_eq_left ht]
    apply congrArg q.avg; funext i
    apply congrArg q.avg; funext j
    by_cases hz : Exchange.count (sampled T i j) (cutEdges Q) ≤ 21 <;>
      simp [localSaving,eq,ht,fixed,total,hz]
  · simp [localSaving,eq,ht,Law.avg_const]

theorem revenue (hD : P.image Fin.castSucc ∈ D) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    let Q := P.image Fin.castSucc
    splitMean hx (asLaw μ) (fun T i j => L.localSaving T i j hx hl δ Q) =
      μ.probEvent (InducesTreeOn P) *
        (onRegion μ P hp).avg (fun S =>
          (Conditioned.draws P hx μ hp).avg (L.fixed hx hl δ Q S)) := by
  let r := rootLaw hx
  let Q := P.image Fin.castSucc
  let f := fun S T => r.avg (fun i => r.avg (fun j => L.fixed hx hl δ Q S ((T,i),j)))
  have fi (S T : Sample n) (hi : insidePart P S.val = insidePart P T.val) (R : Sample n) :
      f S R = f T R := by
    unfold f Q
    simp_rw [L.fixed_in hx hl δ hi]
  have fo (S T : Sample n) (ho : outsidePart P S.val = outsidePart P T.val) (R : Sample n) :
      f R S = f R T := by
    unfold f Q
    simp_rw [L.fixed_out hx hl δ hD ho]
  dsimp only
  rw [L.fixed_weight hx hl δ μ hp]
  simp_rw [Conditioned.draws_avg]
  exact congrArg (μ.probEvent (InducesTreeOn P) * ·) (separated μ hμ hp f fi fo)

end RegionList
end Reservations.Exterior.Trees
