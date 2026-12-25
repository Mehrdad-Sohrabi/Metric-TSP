import Reservations.PathNextBatch

/-!
# §6.7. Capping the stars before completing the forest

Choose one ordinary vertex separately for each isolate. All chosen
adjacencies can be kept simultaneously when completing a heavy basis,
because each participating isolate is a leaf of the enlarged forest. This proof retains the cap on each
individual link without a global upper bound on the completion.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}


variable {B : q.BlockTrees}

theorem capped_stars (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (p : Piece n → Piece n) (hu : ∀ W ∈ I, p W ∈ J ∩ q.ordinary)
    (hi : I ⊆ q.isolates J) :
    (∑ W ∈ I, min 1 (q.bond q.F (p W) W)) ≤ B.completionCap J := by
  let L := I.filter fun W => (q.indexed q.F).Adj (p W) W
  have hb := (mem_filter.mp hj).1
  have h₀ := B.basis J hb
  let H := B.heavy J
  rcases L.eq_empty_or_nonempty with empty|⟨W₀,hw₀⟩
  · apply le_trans (b:=0)
    · refine le_of_eq (sum_eq_zero ?_)
      intro W hw
      have hn : ¬ (q.indexed q.F).Adj (p W) W := fun ha =>
        notMem_empty W (empty ▸ mem_filter.mpr ⟨hw,ha⟩)
      rw [bond,ite_eq_right hn,min_eq_right zero_le_one]
    exact sum_nonneg fun _ _ => q.cap_nn hx _
  have dis (V) (hv : V ∈ L) (W) (hw : W ∈ L) : p V ≠ W := by
    intro eq
    exact (mem_sdiff.mp (mem_filter.mp (hi (mem_filter.mp hw).1)).1).2
      (eq ▸ (mem_inter.mp (hu V (mem_filter.mp hv).1)).2)
  obtain ⟨i,hidx⟩ := q.U_onto (q.blocks.sub _ hb (mem_inter.mp (hu _ (mem_filter.mp hw₀).1)).1)
  letI : Nonempty (Label q.final.card) := ⟨s(i,i)⟩
  have entry (W) (h : W ∈ L) : ∃ e ∈ q.blockEdges J, Sym2.map q.U e = s(p W,W) := by
    obtain ⟨hw,j,k,hj',hk,ha⟩ := mem_filter.mp h
    refine ⟨s(j,k),q.block_mem.mpr ⟨(edgeGraph_adj.mp ha).1,?_,?_⟩,?_⟩
    · rw [hj'];exact (mem_inter.mp (hu W hw)).1
    · rw [hk];exact (mem_sdiff.mp (mem_filter.mp (hi hw)).1).1
    rw [Sym2.map_mk,hj',hk]
  choose! e he use using entry
  have hin : Set.InjOn e L := by
    intro V hv W hw hh
    have h : s(p V,V) = s(p W,W) :=
      (use V hv).symm.trans ((congrArg (Sym2.map q.U) hh).trans (use W hw))
    rcases Sym2.eq_iff.mp h with h|h
    · exact h.2
    exact (dis V hv W hw h.1).elim
  have hf := (q.block_sub J).trans q.F_sub
  have sub : H ∪ L.image e ⊆ q.blockEdges J := union_subset
    (h₀.sub.trans inter_subset_right) (image_subset_iff.mpr he)
  obtain ⟨Y,hy,hk⟩ := Paths.Graphic.extend (sub.trans hf)
    (subset_union_left (s₁:=H) (s₂:=L.image e)) h₀.acyclic
  have kept : L.image e ⊆ Y \ H := by
    intro f hf
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hf
    obtain ⟨hwI,had⟩ := mem_filter.mp hw
    have hw₀ := hi hwI
    have he₀ : e W ∉ H := by
      intro h
      obtain ⟨j,k,hj',hk',ha⟩ := had
      have eq : e W = s(j,k) := Sym2.map.injective q.U_inj (by rw [use _ hw,Sym2.map_mk,hj',hk'])
      rw [eq] at h
      rw [← hk'] at hw₀
      exact q.isolate_no_heavy hj h₀ hw₀
        (q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨h,ha.ne⟩).symm)
    refine mem_sdiff.mpr ⟨?_,he₀⟩
    by_contra hn
    have no (V) (ha : (q.indexed Y).Adj W V) : False := by
      obtain ⟨f,hf,eq⟩ := OnTree.realizes ha
      rcases mem_union.mp (hy.sub hf) with h|h
      · obtain ⟨j,k,rfl,rfl,adj⟩ := ha
        have he : f = s(j,k) := Sym2.map.injective q.U_inj eq
        rw [he] at h
        exact q.isolate_no_heavy hj h₀ hw₀
          (q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨h,adj.ne⟩))
      obtain ⟨V',hv',rfl⟩ := mem_image.mp h
      rw [use _ hv'] at eq
      rcases Sym2.eq_iff.mp eq with h|h
      · exact dis V' hv' W hw h.1
      exact hn (h.2 ▸ hf)
    obtain ⟨j,k,hj',hk',ha⟩ := had
    have h : (edgeGraph Y).Reachable k j := by
      rw [hy.reach]
      have eq : e W = s(j,k) := Sym2.map.injective q.U_inj (by rw [use _ hw,Sym2.map_mk,hj',hk'])
      have he' := mem_image_of_mem e hw
      rw [eq] at he'
      exact (edgeGraph_adj.mpr ⟨mem_union_right H he',ha.ne⟩).reachable.symm
    have eq : k = j := by
      refine propagate_reachable h (fun a => k = a) rfl ?_
      intro a v ha he'
      subst a
      exact (no _ (hk' ▸ q.indexed_adj.mpr he')).elim
    exact ha.ne eq.symm
  obtain ⟨W,hW,hw⟩ := Paths.Graphic.extend hf (hy.sub.trans sub) hy.acyclic
  have hs : L.image e ⊆ W \ H := kept.trans (sdiff_subset_sdiff hw Subset.rfl)
  have net := (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => q.cap_nn hx _)).trans
    ((B.best _ hb).best W hW (hk.trans hw))
  rw [sum_image hin] at net
  refine le_trans (le_of_eq ?_) net
  have hh : (∑ V ∈ L, min 1 (q.bond q.F (p V) V)) = (∑ V ∈ I, min 1 (q.bond q.F (p V) V)) :=
    sum_subset (filter_subset _ _) (fun V hv hn => by
      have no : ¬ (q.indexed q.F).Adj (p V) V := fun ha => hn (mem_filter.mpr ⟨hv,ha⟩)
      rw [bond,ite_eq_right no,min_eq_right zero_le_one])
  rw [← hh]
  refine sum_congr rfl fun V hv => ?_
  rw [bond,ite_eq_left (mem_filter.mp hv).2,cap,q.oriented_mass (use _ hv)]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.capped_stars
