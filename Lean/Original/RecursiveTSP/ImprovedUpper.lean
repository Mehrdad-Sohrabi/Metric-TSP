import RecursiveTSP.SectorPart

/-! Sharper sector bound when the first reference edge is marked. -/
noncomputable section
namespace RecursiveTSP.Retention.Pairing
open TSPGap Finset

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : RootEdge n} {R : Labels n}
    {U V : Shore n}

theorem improved_upper (p : Pairing x r R) (hx : x ∈ subtourLP n) (hp : p.middleShore)
    (hs : p.S ⊂ U) (hd : Disjoint U V) (hU : full U R) (hV : full V R)
    (hf : p.f ∈ betweenEdges U V) (ha : AvoidsRootEdge r U) (hm : cutSum x U ≤ 2.003) :
    (∑ e ∈ p.labels, x e) ≤ 1+0.00025+0.003/2 := by
  have hw : SplitWitness r p.S U :=
    ⟨sdiff_nonempty.mpr hs.2,by rw [inter_eq_right.mpr hs.1]; exact hp.1.nonempty,ha⟩
  have hsub : interface U p.S ⊆ p.flip.labels := by
    rw [interface,inter_eq_right.mpr hs.1,LaminarTree.between_swap]
    exact (p.flip.correspondence hp hs.1 hd hU hV hf).1
  have hsum : (∑ e ∈ p.labels, x e) + (∑ e ∈ p.flip.labels, x e) ≤ 2.00025 := by
    rw [← sum_union p.disjoint,p.partition]
    exact p.small
  have h := (hw.interface_mass hx).trans
    (sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hx.1 e))
  linarith only [h,hm,hsum]

end RecursiveTSP.Retention.Pairing
