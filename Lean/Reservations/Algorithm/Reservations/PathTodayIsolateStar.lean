import Reservations.PathTodaySole

/-!
# §6.7. Joint completion credit for all isolate neighbours

Starting with the heavy basis, insert simultaneously the chords from
one ordinary vertex to every adjacent isolated terminal. Each of these
terminals is isolated in the basis, so the spanning forest on the
enlarged set must keep every inserted edge.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H T : Labels q.final.card} {B : q.BlockTrees}

theorem isolate_star_covered (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) (hc : B.completionCap J < 1) :
    (∑ W ∈ q.isolates J, q.bond q.F U W) ≤ B.completionCap J := by
  let L := (q.isolates J).filter fun W => (q.indexed q.F).Adj U W
  have hb := (mem_filter.mp hj).1
  have h₀ := B.basis J hb
  let H := B.heavy J
  obtain ⟨i,hi⟩ := q.U_onto (q.blocks.sub _ hb (mem_inter.mp hu).1)
  letI : Nonempty (Label q.final.card) := ⟨s(i,i)⟩
  have entry (W) (h : W ∈ L) : ∃ e ∈ q.blockEdges J, Sym2.map q.U e = s(U,W) := by
    obtain ⟨hw,he⟩ := mem_filter.mp h
    obtain ⟨i,j,rfl,rfl,ha⟩ := he
    exact ⟨s(i,j),q.block_mem.mpr ⟨(edgeGraph_adj.mp ha).1,(mem_inter.mp hu).1,
      (mem_sdiff.mp (mem_filter.mp hw).1).1⟩,rfl⟩
  choose! e he use using entry
  have hin : Set.InjOn e L := by
    intro V hv W hw hh
    have h : s(U,V) = s(U,W) :=
      (use V hv).symm.trans ((congrArg (Sym2.map q.U) hh).trans (use W hw))
    rcases Sym2.eq_iff.mp h with h|h
    · exact h.2
    exact ((mem_filter.mp hv).2.ne h.2.symm).elim
  have hf := (q.block_sub J).trans q.F_sub
  have sub : H ∪ L.image e ⊆ q.blockEdges J := union_subset
    (h₀.sub.trans inter_subset_right) (image_subset_iff.mpr he)
  obtain ⟨Y,hy,hk⟩ := Paths.Graphic.extend (sub.trans hf)
    (subset_union_left (s₁:=H) (s₂:=L.image e)) h₀.acyclic
  have kept : L.image e ⊆ Y \ H := by
    intro f hf
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hf
    obtain ⟨hw₀,had⟩ := mem_filter.mp hw
    have he₀ : e W ∉ H := by
      intro h
      obtain ⟨j,k,rfl,rfl,ha⟩ := had
      have eq : e (q.U k) = s(j,k) := Sym2.map.injective q.U_inj (use _ hw)
      rw [eq] at h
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
      · exact had.ne h.1
      exact hn (h.2 ▸ hf)
    obtain ⟨j,k,rfl,rfl,ha⟩ := had
    have h : (edgeGraph Y).Reachable k j := by
      rw [hy.reach]
      have eq : e (q.U k) = s(j,k) := Sym2.map.injective q.U_inj (use _ hw)
      have he' := mem_image_of_mem e hw
      rw [eq] at he'
      exact (edgeGraph_adj.mpr ⟨mem_union_right H he',ha.ne⟩).reachable.symm
    have eq : k = j := by
      refine propagate_reachable h (fun a => k = a) rfl ?_
      intro a v ha he'
      subst a
      exact (no _ (q.indexed_adj.mpr he')).elim
    exact ha.ne eq.symm
  obtain ⟨W,hW,hw⟩ := Paths.Graphic.extend hf (hy.sub.trans sub) hy.acyclic
  have hs : L.image e ⊆ W \ H := kept.trans (sdiff_subset_sdiff hw Subset.rfl)
  have net := (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => q.cap_nn hx _)).trans
    ((B.best _ hb).best W hW (hk.trans hw))
  rw [sum_image hin] at net
  refine le_trans (le_of_eq ?_) net
  have hh : (∑ V ∈ L, q.bond q.F U V) = (∑ V ∈ q.isolates J, q.bond q.F U V) :=
    sum_subset (filter_subset _ _) (fun V hv hn =>
      ite_eq_right (fun ha => hn (mem_filter.mpr ⟨hv,ha⟩)))
  rw [← hh]
  refine sum_congr rfl fun V hv => ?_
  have h := isolate_chord_covered hx hj hu (mem_filter.mp hv).1 hc
  rw [bond,ite_eq_left (mem_filter.mp hv).2] at h
  rw [bond,ite_eq_left (mem_filter.mp hv).2,cap,q.oriented_mass (use _ hv),
    min_eq_right (h.trans hc.le)]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.isolate_star_covered
