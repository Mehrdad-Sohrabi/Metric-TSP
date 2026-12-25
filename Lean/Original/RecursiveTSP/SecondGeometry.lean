import RecursiveTSP.ThreeCases
import RecursiveTSP.Deferred

/-!
# The second interface of a nondeferred shore

The marked mass on the interface goes from S to the opposite extremal
shore. Equality with the near extremal shore would defer this payment.
-/
noncomputable section
namespace RecursiveTSP.Classification
open TSPGap Finset Price Retention Exterior

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n} {B : Bundles c x}
  {μ : TreeDist n (r.restrict x)} {d : Grid c x} {links : ∀ h : ↥B.family, Link x r h.val}
  {S U V : Shore n} {I J : Labels n}

private theorem opposite_mass (hx : x ∈ subtourLP n) (he : S ⊆ U) (hd : Disjoint U V)
    (hj : J ⊆ betweenEdges U V) (hm : 0.991375 ≤ ∑ e ∈ J, x e) (hc : J ⊆ cutEdges S) :
    0.991375 ≤ pairSum x S V := by
  rw [← sum_betweenEdges x (hd.mono_left he)]
  refine hm.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hx.1 _))
  intro e h
  have hs := hc h
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp (hj h)).2
  have hns : v ∉ S := fun hh => disjoint_left.mp hd (he hh) hv
  exact mem_betweenEdges_pair.mpr (.inl
    ⟨((mem_cutEdges_pair.mp hs).resolve_right (fun hh => hns hh.1)).1,hv⟩)

theorem second_geometry (a : Actual d links) (laws : ∀ h, BoundaryLaw μ (links h).data)
    (hs : Small x r S) (hn : ¬Deferred links laws a.hx S) (k : ↥B.family)
    (he : S ⊆ (links k).U ∨ S ⊆ (links k).V) (hj : J ⊆ k.val)
    (hm : 0.991375 ≤ ∑ e ∈ J, x e) (hc : J ⊆ cutEdges S)
    (hr : (∑ e ∈ cutEdges S \ (I ∪ J), x e) ≤ 0.017+1.5*0.00025)
    (hi : Disjoint I B.marked ∨ ∃ h : ↥B.family, I = h.val ∧ ∃ A U V,
        ((A = (links h).A ∧ U = (links h).U ∧ V = (links h).V) ∨
          (A = (links h).B ∧ U = (links h).V ∧ V = (links h).U)) ∧
        S ⊂ U ∧ A ⊆ S ∧ cutSum x U ≤ 2.00025 ∧ 0.9915 ≤ pairSum x S V) :
    ∃ A U V, ((A = (links k).A ∧ U = (links k).U ∧ V = (links k).V) ∨
      (A = (links k).B ∧ U = (links k).V ∧ V = (links k).U)) ∧
      S ⊂ U ∧ 0.991375 ≤ pairSum x S V := by
  have hne : ¬ (S = (links k).U ∨ S = (links k).V) :=
    fun hh => hn (deferred_of_parts links laws a.hx hs k hh hj hr hi)
  have h := hj.trans (links k).extremal_bundle
  rcases he with he | he
  · exact ⟨_,_,_,.inl ⟨rfl,rfl,rfl⟩,Finset.ssubset_iff_subset_ne.mpr
      ⟨he,fun eq => hne (.inl eq)⟩,opposite_mass a.hx he (links k).sep h hm hc⟩
  rw [flip_between] at h
  exact ⟨_,_,_,.inr ⟨rfl,rfl,rfl⟩,Finset.ssubset_iff_subset_ne.mpr
    ⟨he,fun eq => hne (.inr eq)⟩,opposite_mass a.hx he (links k).sep.symm h hm hc⟩

end RecursiveTSP.Classification
