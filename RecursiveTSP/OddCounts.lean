import RecursiveTSP.SectorPart

/-!
# Odd cuts in a clean extremal pair

When a clean proposal pays at an odd small cut, either the sector
toward its bundle is empty or the other sector contains two tree edges.
The extremal side is connected, so the even count cannot be zero.
-/
noncomputable section
namespace RecursiveTSP.Retention.Pairing
open TSPGap Finset Exterior

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : RootEdge n} {h : Labels n}
  {μ : TreeDist n (r.restrict x)} {A U V : Shore n} {T R : Labels n}

theorem odd_counts (p : Pairing x r R) (hp : p.middleShore) (l : Link x r h)
    (K : BoundaryLaw μ l.data) (hx : x ∈ subtourLP n)
    (hT : μ.prob T ≠ 0) (ha : (K.plan hx).chance hx T ≠ 0)
    (hc : PairPlan.Clean l.A l.B l.U l.V T) (hs : Classification.Small x r p.S)
    (hor : (A = l.A ∧ U = l.U ∧ V = l.V) ∨ (A = l.B ∧ U = l.V ∧ V = l.U))
    (hsub : p.S ⊂ U) (hm : 0.991375 ≤ pairSum x p.S V)
    (hU : full U R) (hV : full V R) (hg : p.g ∈ h) (ho : Odd (cutEdges p.S ∩ T).card) :
    (p.flip.labels ∩ T).card = 0 ∧ ¬ A ⊆ p.S ∨
      2 ≤ (betweenEdges p.S (U \ p.S) ∩ T).card ∧
      2 ≤ (p.labels ∩ T).card ∧ (p.flip.labels ∩ T).card ≠ 0 := by
  obtain ⟨hcut,hmax,hchild⟩ := l.cleanPart K hx hT ha hc hs hor hsub hm
  have hd : Disjoint U V ∧ full U T ∧ p.g ∈ betweenEdges U V := by
    rcases hor with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · exact ⟨l.sep,hc.1,l.extremal_bundle hg⟩
    rw [LaminarTree.between_swap]
    exact ⟨l.sep.symm,hc.2.1,l.extremal_bundle hg⟩
  obtain ⟨hi,hj⟩ := p.sector_counts hp hsub.1 hd.1 hU hV hd.2.2 hcut
  by_cases hz : (p.flip.labels ∩ T).card = 0
  · exact .inl ⟨hz,fun h => by have := hchild h; omega⟩
  have hpos : 0 < (betweenEdges p.S (U \ p.S) ∩ T).card := by
    have hu := hd.2.1
    have hdis : Disjoint p.S (U \ p.S) := disjoint_sdiff_self_right
    have hcnt := card_internal_union_inter hdis T
    have hcard := card_union_of_disjoint hdis
    rw [union_sdiff_of_subset hsub.1] at hcnt hcard
    have ha' := card_internal_inter_add_one_le (μ.support_spanningTree _ hT) hs.nonempty
    have hb := card_internal_inter_add_one_le (μ.support_spanningTree _ hT)
      (sdiff_nonempty.mpr hsub.2)
    unfold full at hu
    omega
  rw [← p.partition,union_inter_distrib_right,
    card_union_of_disjoint (p.disjoint.mono inter_subset_left inter_subset_left),Nat.odd_iff] at ho
  exact .inr ⟨by omega,by omega,hz⟩

end RecursiveTSP.Retention.Pairing
