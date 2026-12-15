import RecursiveTSP.CleanPart
import RecursiveTSP.PartnerFamilies

/-!
# Aligning the small-shore counts with its two reference sectors

If the opposite reference edge belongs to the marked interface, its
deletion leaves the two connected extremal shores on opposite sides.
The part of the small-shore cut still internal to its extremal shore
therefore uses the first sector, while all opposite-side labels use
the second sector.
-/
noncomputable section
namespace RecursiveTSP.Retention.Pairing
open Finset TSPGap

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : RootEdge n} {R T : Labels n}
  {U V : Shore n} (p : Pairing x r R)

theorem correspondence (hp : p.middleShore) (hu : p.S ⊆ U) (hd : Disjoint U V)
    (hU : full U R) (hV : full V R) (hg : p.g ∈ betweenEdges U V) :
    betweenEdges p.S (U \ p.S) ⊆ p.labels ∧ betweenEdges p.S V ⊆ p.flip.labels := by
  obtain ⟨u,h₁,v,h₂,hg'⟩ := (mem_filter.mp hg).2
  have hgu : p.g ∉ internalEdges U := by
    rw [hg']
    exact fun h => disjoint_left.mp hd (mem_internalEdges_pair.mp h).2.2 h₂
  have hgv : p.g ∉ internalEdges V := by
    rw [hg']
    exact fun h => disjoint_left.mp hd h₁ (mem_internalEdges_pair.mp h).2.1
  have hs := p.middle_of_connected hp.1
  have hdu : Disjoint U p.L := by
    obtain ⟨a,ha⟩ := p.first.second
    have ha' := (mem_inter.mp ha).2
    exact (p.pair.right.whole p.tree hU hgu).resolve_left fun h =>
      (mem_middle.mp (hs ▸ ha' : a ∈ middle p.A p.L)).2 (h (hu ha'))
  have hsv : V ⊆ p.L := by
    have hcross := p.pair.right.crossing
    rw [hg',mem_cutEdges_pair] at hcross
    have hvL := (hcross.resolve_left fun h => disjoint_left.mp hdu h₁ h.1).1
    exact (p.pair.right.whole p.tree hV hgv).resolve_right fun h =>
      disjoint_left.mp h h₂ hvL
  constructor
  · intro e he
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
    have hbA : b ∈ p.A := by
      by_contra hn
      have hm := mem_middle.mpr (show b ∉ p.A ∧ b ∉ p.L from
        ⟨hn,disjoint_left.mp hdu (mem_sdiff.mp hb).1⟩)
      exact (mem_sdiff.mp hb).2 (hs.symm ▸ hm)
    exact mem_betweenEdges_pair.mpr (.inr ⟨hbA,hs ▸ ha⟩)
  · intro e he
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
    have hmid : a ∈ middle p.L p.A := by rw [middle_comm,← hs]; exact ha
    exact mem_betweenEdges_pair.mpr (.inr ⟨hsv hb,hmid⟩)

private theorem sector_eq {A B C D : Labels n} (h : Disjoint A B)
    (ha : C ⊆ A) (hb : D ⊆ B) (hc : A ∩ T ⊆ C ∪ D) : A ∩ T = C ∩ T := by
  refine Subset.antisymm ?_ (inter_subset_inter_right ha)
  intro e he
  exact mem_inter.mpr ⟨(mem_union.mp (hc he)).resolve_right fun hd =>
    disjoint_left.mp h (mem_inter.mp he).1 (hb hd),(mem_inter.mp he).2⟩

theorem sector_counts (hp : p.middleShore) (hu : p.S ⊆ U) (hd : Disjoint U V)
    (hU : full U R) (hV : full V R) (hg : p.g ∈ betweenEdges U V)
    (hc : T ∩ cutEdges p.S ⊆ betweenEdges p.S (U \ p.S) ∪ betweenEdges p.S V) :
    (p.labels ∩ T).card = (betweenEdges p.S (U \ p.S) ∩ T).card ∧
    (p.flip.labels ∩ T).card = (betweenEdges p.S V ∩ T).card := by
  obtain ⟨ha,hb⟩ := p.correspondence hp hu hd hU hV hg
  rw [inter_comm] at hc
  refine ⟨congrArg card (sector_eq p.disjoint ha hb ((inter_subset_inter_right p.subset).trans hc)),
    congrArg card (sector_eq p.disjoint.symm hb ha ?_)⟩
  rw [union_comm]
  exact (inter_subset_inter_right p.flip.subset).trans hc

end RecursiveTSP.Retention.Pairing
