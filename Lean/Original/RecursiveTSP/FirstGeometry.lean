import RecursiveTSP.ThreeCases

/-! Geometry of an extendible whole-bundle separation. -/
noncomputable section
namespace RecursiveTSP.Classification
open TSPGap Finset Price Geometry

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {d : Grid c x} {links : ∀ h : ↥B.family, Link x r h.val}
  {S Q D A C U V : Shore n}

private theorem first_side (hx : x ∈ subtourLP n) (hq : Small x r Q) (hlt : S ⊂ Q)
    (he : Same (A ∪ C) S Q) (hm : Marked x r.u₀ A C)
    (hu : Extremal x r.u₀ A C U) (hv : Extremal x r.u₀ C A V)
    (ha : A ⊆ S) (hd : Disjoint S C) :
    S ⊂ U ∧ A ⊆ S ∧ cutSum x U ≤ 2.00025 ∧ 0.9915 ≤ pairSum x S V := by
  have hd' : Disjoint Q C := by
    refine disjoint_left.mpr ?_
    intro w hw hc
    have h : w ∈ (A ∪ C) ∩ S := by
      rw [show (A ∪ C) ∩ S = (A ∪ C) ∩ Q from he]
      exact mem_inter.mpr ⟨mem_union_right _ hc,hw⟩
    exact disjoint_left.mp hd (mem_inter.mp h).2 hc
  have hsub := hu.largest Q ⟨ha.trans hlt.1,hd',hq.avoids.1,hq.mass⟩
  have hstrict := Finset.ssubset_of_ssubset_of_subset hlt hsub
  exact ⟨hstrict,ha,hu.same_or_small.resolve_left (fun h => hstrict.2 (h.symm ▸ ha)),
    (hm.mass hx).trans (mass_mono hx ha hv.inside)⟩

theorem first_geometry (a : Actual d links) (_hs : Small x r S) (hq : Small x r Q)
    (hlt : S ⊂ Q) (he : Same D S Q) (h : ↥B.family)
    (hd : D = (links h).A ∪ (links h).B) (hsep : Separates (links h) S) :
    ∃ A U V,
      ((A = (links h).A ∧ U = (links h).U ∧ V = (links h).V) ∨
       (A = (links h).B ∧ U = (links h).V ∧ V = (links h).U)) ∧
      S ⊂ U ∧ A ⊆ S ∧ cutSum x U ≤ 2.00025 ∧ 0.9915 ≤ pairSum x S V := by
  rw [hd] at he
  rcases hsep with ⟨hi,hc⟩ | ⟨hi,hc⟩
  · exact ⟨_,_,_,.inl ⟨rfl,rfl,rfl⟩,first_side a.hx hq hlt he (links h).marked
      (links h).left (links h).right hi hc⟩
  rw [union_comm] at he
  exact ⟨_,_,_,.inr ⟨rfl,rfl,rfl⟩,first_side a.hx hq hlt he (links h).marked.flip
    (links h).right (links h).left hi hc⟩

end RecursiveTSP.Classification
