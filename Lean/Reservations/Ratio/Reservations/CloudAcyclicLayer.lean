import Reservations.CloudAcyclicPayments

/-! # Specialization to a tight layer of the path estimate

At zero surplus, each selected image contains exactly one selected
component prior to contraction. Both exits of that component are
active. Every isolated exit is absorbed into this same component. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S : Labels q.final.card}
namespace Orientation
variable (o : q.Orientation H J)

theorem active_exit (g : q.Assignments J S) (hj : J ∈ q.cyclic)
    (hh : Forest H (q.heavyPool J)) {w : ℝ}
    (tiny : ∀ K ∈ Residual.selected (q.indexed (H ∪ S ∪ o.edges w)) J (q.uncounted J w),
       smallImage (q.indexed (H ∪ o.edges w)) (q.indexed (H ∪ S))
         (q.indexed (H ∪ S ∪ o.edges w)) J (q.uncounted J w) K)
    (xt : U ∈ taken (q.indexed (H ∪ o.edges w)) J (q.uncounted J w)) :
    (∃ Y, U ≠ Y ∧ cluster (q.indexed (H ∪ o.edges w)) J U ∩ q.uncounted J w = {U,Y}) ∧
    (U ∉ q.uncountedHeavy J w →
      (∀ p ∈ J, (core R.graph J).Adj U p → p ∈ q.terminals J) ∧
      ∃ z ∈ cluster (q.indexed (H ∪ o.edges w)) J U,
        z ∉ q.terminals J ∧ (J.filter ((core R.graph J).Adj z)).card = 2 ∧
        ¬connectedOn (core R.graph J) ((J.erase z).erase U)) := by
  let A := q.indexed (H ∪ o.edges w)
  let M := q.indexed (H ∪ S ∪ o.edges w)
  let C := cluster A J U
  let K := cluster M J U
  let E := q.uncounted J w
  have layer := g.layer hj hh o w
  have xu := (mem_sdiff.mp xt).1
  have xj := q.uncounted_sub J w xu
  have xn := (mem_sdiff.mp (mem_sdiff.mp xu).1).2
  have cs : C ∈ Residual.selected A J E := taken_cluster layer.sub xt
  have ck : C ⊆ K := monotone_cluster layer.direct _
  have ks : K ∈ Residual.selected M J E := mem_selected.mpr ⟨mem_image_of_mem _ xj,
    (mem_selected.mp cs).2.mono (sdiff_subset_sdiff ck Subset.rfl)⟩
  have km := (mem_selected.mp ks).1
  obtain ⟨none,C',single,size⟩ := tiny _ ks
  have eq : C = C' := by
    have h : C ∈ inside A J E K := mem_filter.mpr ⟨cs,ck⟩
    rw [single] at h
    exact mem_singleton.mp h
  subst C'
  have hit : U ∈ C ∩ E := mem_inter.mpr ⟨cluster_self _ xj,xu⟩
  constructor
  · change (C ∩ E).card = 2 at size
    obtain ⟨Y,eq⟩ := card_eq_one.mp (show ((C ∩ E).erase U).card = 1 by rw [card_erase_of_mem hit,size])
    have yu : Y ∈ (C ∩ E).erase U := by rw [eq]; exact mem_singleton_self _
    exact ⟨Y,(mem_erase.mp yu).1.symm,by
      change C ∩ E = {U,Y}
      rw [← eq,insert_erase hit]⟩
  intro hn
  have iso : U ∈ q.isolates J := by
    by_contra no
    exact hn (mem_sdiff.mpr ⟨xu,no⟩)
  have is := (mem_filter.mp iso).2
  refine ⟨fun p pj e => mem_sdiff.mpr ⟨pj,
    fun po => disjoint_left.mp is (mem_usable.mpr ⟨pj,e.1,e.2⟩) po⟩,?_⟩
  have outside : ¬ K ⊆ E := by
    obtain ⟨p,hp⟩ := (mem_selected.mp ks).2
    exact fun h => (mem_sdiff.mp hp).2 (h (mem_sdiff.mp hp).1)
  have notFree : U ∉ unabsorbed (q.indexed (H ∪ S)) J E := by
    intro h
    have live : U ∈ K ∩ surviving (q.indexed (H ∪ S)) M J E := mem_inter.mpr
      ⟨cluster_self _ xj,mem_sdiff.mpr ⟨h,fun hm => outside (mem_filter.mp hm).2⟩⟩
    exact (card_pos.mpr ⟨U,live⟩).ne' none
  obtain ⟨z,zj,edge⟩ : ∃ z ∈ J, (q.indexed (H ∪ S)).Adj U z := by
    by_contra! no
    apply notFree
    refine mem_filter.mpr ⟨xu,fun v hv => ?_⟩
    have h : v = U := propagate_reachable (mem_cluster.mp hv).2 (fun z => z = U) rfl
      (fun a b ha he => (no b he.2.2 (by rw [← ha]; exact he.1)).elim)
    exact h ▸ xu
  have star := (q.indexed_union edge).resolve_left (fun he =>
    disjoint_left.mp is (q.basis_core hj hh he) ((q.basis_touches hh he).resolve_left xn))
  have leaf : U ∈ g.leaves := by
    rcases g.only U z star with h|h
    · exact h.1
    exact (xn (h.2 ▸ g.host z h.1)).elim
  obtain ⟨_,zo,_,_,sep⟩ := g.leaf_separates star leaf
  have zk : z ∈ K := component_adj km (cluster_self M xj) zj (layer.star edge)
  have zn : z ∉ E := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 zo
  have zc : z ∈ C := by
    have cl : cluster A J z ∈ clusters A J := mem_image_of_mem _ zj
    have live : cluster A J z ∈ inside A J E K := mem_filter.mpr
      ⟨mem_selected.mpr ⟨cl,z,mem_sdiff.mpr ⟨cluster_self _ zj,zn⟩⟩,
       contains_component layer.direct cl (cluster_self _ zj) km zk⟩
    rw [single,mem_singleton] at live
    rw [← live]
    exact cluster_self _ zj
  refine ⟨z,zc,fun h => (mem_sdiff.mp h).2 zo,?_,sep⟩
  rw [core_neighbors]
  exact q.ordinary_degree (mem_filter.mp hj).1 zj zo

theorem exit_layer (g : q.Assignments J S) (hj : J ∈ q.cyclic)
    (hh : Forest H (q.heavyPool J)) {w : ℝ}
    (tiny : ∀ K ∈ Residual.selected (q.indexed (H ∪ S ∪ o.edges w)) J (q.uncounted J w),
       smallImage (q.indexed (H ∪ o.edges w)) (q.indexed (H ∪ S))
         (q.indexed (H ∪ S ∪ o.edges w)) J (q.uncounted J w) K)
    (live : (J ∩ q.ordinary).Nonempty)
    (many : 3 ≤ (q.uncounted J w).card)
    (counted : ∀ v ∈ q.terminals J \ q.uncounted J w,
      2 ≤ ((q.terminals J).filter ((core R.graph J).Adj v)).card) :
    ExitLayer (core R.graph J) (q.indexed (H ∪ o.edges w)) J (q.terminals J)
      (q.uncounted J w) (q.uncountedHeavy J w) := by
  obtain ⟨v,hv⟩ := live
  obtain ⟨vj,vo⟩ := mem_inter.mp hv
  exact ⟨(mem_filter.mp hj).2.core_biconnected,o.retained hh hj w,sdiff_subset,
    q.terminal_sub J,⟨v,mem_sdiff.mpr ⟨vj,fun t => (mem_sdiff.mp t).2 vo⟩⟩,
    many,counted,fun _ xt => (o.active_exit g hj hh tiny xt).1,
    fun _ xt => (o.active_exit g hj hh tiny xt).2⟩

end Orientation
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Orientation.exit_layer
