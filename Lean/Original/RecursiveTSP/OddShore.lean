import RecursiveTSP.CleanWeight
import RecursiveTSP.TerminalGeometry

/-! A clean discount vanishes on either odd extremal shore. -/
noncomputable section
namespace RecursiveTSP.Classification
open TSPGap Finset Price Retention Geometry Exterior TerminalReference CleanLabels Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {μ : TreeDist n (r.restrict x)}
  (links : ∀ h : ↥B.family, Link x r h.val)
  (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)

theorem odd_zero (h : ↥B.family) {e : Sym2 (Fin n)} (he : e ∈ h.val)
    {T : Labels n} (hT : μ.prob T ≠ 0) {S : Shore n}
    (ho : Odd (cutEdges S ∩ T).card) (hs : S = (links h).U ∨ S = (links h).V) :
    cleanDiscount links laws hx T e = 0 := by
  rw [clean_label links laws hx h T he]
  apply mul_eq_zero_of_right
  by_contra hc
  obtain ⟨hf,ha⟩ := (links h).cleanChance_ne (laws h) hx hc
  have he := ((laws h).plan hx).clean_even hx hT ha (links h).sep rfl
    sdiff_subset sdiff_subset hf
  have hcount : (cutEdges S ∩ T).card = 2 :=
    hs.elim (fun h => h.symm ▸ he.1) (fun h => h.symm ▸ he.2)
  rw [hcount,Nat.odd_iff] at ho
  omega

theorem unmarked_zero {e : Sym2 (Fin n)} (he : e ∉ B.marked) (T : Labels n) :
    cleanDiscount links laws hx T e = 0 := by
  simp [cleanDiscount,failedDiscount,Acceptance.discount,he]

theorem remainder_mass {S : Shore n} {F G : Labels n} (hs : cutSum x S ≤ 2.00025)
    (hf : F ⊆ cutEdges S) (hg : G ⊆ cutEdges S) (hd : Disjoint F G)
    (hm : 2 - 0.017 - 0.5*0.00025 ≤ (∑ e ∈ F, x e) + ∑ e ∈ G, x e) :
    (∑ e ∈ cutEdges S \ (F ∪ G), x e) ≤ 0.017+1.5*0.00025 := by
  rw [sum_sdiff_eq_sub (union_subset hf hg),sum_union hd,← cutSum]
  linarith only [hs,hm]

end RecursiveTSP.Classification
