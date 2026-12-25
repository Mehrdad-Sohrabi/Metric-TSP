import Reservations.PathImages

/-! # Exits in the graph induced by all terminals

Consider one height layer. The retained graph A can discard edges
between two uncounted terminals. In the core graph G induced by all
terminals W, these edges are present. Hence a component of the terminal
graph which meets an uncounted terminal also meets two distinct
uncounted exits of selected components of A. -/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure
set_option maxHeartbeats 2000000

variable {V : Type*} [DecidableEq V] {G A : SimpleGraph V} {J U W C D : Finset V} {X Y : V}

theorem taken_cluster (hU : U ⊆ J) (hx : X ∈ taken A J U) :
    cluster A J X ∈ selected A J U := by
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
  obtain ⟨z,hz,hzu⟩ := not_subset.mp (show ¬cluster A J X ⊆ U from
    fun e => hn (mem_filter.mpr ⟨hu,e⟩))
  exact mem_selected.mpr ⟨mem_image_of_mem _ (hU hu),z,mem_sdiff.mpr ⟨hz,hzu⟩⟩

/-- An edge from an omitted uncounted terminal can only go to another
uncounted terminal, which is present in the same terminal component. -/
theorem off_core_edge (keep : Retains G A J U) (hu : U ⊆ W) (hw : W ⊆ J)
    (hc : D ∈ clusters G W) (hX : X ∈ D) (hx : X ∈ unabsorbed A J U)
    (hy : Y ∈ J) (e : G.Adj X Y) : Y ∈ D ∩ U := by
  have y : Y ∈ U := by
    by_contra no
    have r := keep _ hy no _ (hw (component_sub hc hX)) e.symm
    exact no ((mem_filter.mp hx).2 (mem_cluster.mpr ⟨hy,r.symm⟩))
  exact mem_inter.mpr ⟨component_adj hc hX (hu y) e,y⟩

/-- From a terminal component meeting an uncounted vertex we can
reach an active exit, even when the original vertex was omitted. -/
theorem terminal_exit (bic : Biconnected G J) (keep : Retains G A J U)
    (hu : U ⊆ W) (hw : W ⊆ J) (live : (J \ W).Nonempty)
    (hc : D ∈ clusters G W) (hit : (D ∩ U).Nonempty) :
    (D ∩ taken A J U).Nonempty := by
  obtain ⟨s,hs⟩ := live
  have sub : D ∩ U ⊂ J :=
    ⟨inter_subset_right.trans (hu.trans hw), fun h => (mem_sdiff.mp hs).2
      (component_sub hc (mem_inter.mp (h (mem_sdiff.mp hs).1)).1)⟩
  obtain ⟨a,ha,b,hb,e,bn⟩ := cross_of_connected bic.connected sub hit
  obtain ⟨ad,au⟩ := mem_inter.mp ha
  exact ⟨a,mem_inter.mpr ⟨ad,mem_sdiff.mpr ⟨au,fun h =>
    bn (off_core_edge keep hu hw hc ad h hb e)⟩⟩⟩

/-- Remove the other exit Y. A crossing from the selected component
must start at X. Its far endpoint is an uncounted terminal outside the
component, which can itself be an omitted vertex. -/
theorem exit_exterior (bic : Biconnected G J) (keep : Retains G A J U)
    (hu : U ⊆ W) (hw : W ⊆ J) (many : 3 ≤ U.card)
    (hc : D ∈ clusters G W) (hX : X ∈ D) (hs : C ∈ clusters A J)
    (xy : X ≠ Y) (pair : C ∩ U = {X,Y}) : ((D ∩ U).erase X).Nonempty := by
  have xc := (mem_inter.mp (show X ∈ C ∩ U by rw [pair]; simp)).1
  have yc := (mem_inter.mp (show Y ∈ C ∩ U by rw [pair]; simp)).1
  have yj := component_sub hs yc
  have sub : C.erase Y ⊂ J.erase Y := by
    refine ⟨erase_subset_erase _ (component_sub hs),fun h => ?_⟩
    have low : U ⊆ C ∩ U := by
      intro z hz
      refine mem_inter.mpr ⟨?_,hz⟩
      rcases eq_or_ne z Y with rfl | ne
      · exact yc
      exact (mem_erase.mp (h (mem_erase.mpr ⟨ne,hw (hu hz)⟩))).2
    have := card_le_card low
    rw [pair,card_pair xy] at this
    omega
  obtain ⟨a,ha,b,hb,e,bn⟩ := cross_of_connected (bic.erase Y yj) sub
    ⟨X,mem_erase.mpr ⟨xy,xc⟩⟩
  obtain ⟨ay,ac⟩ := mem_erase.mp ha
  obtain ⟨by',bj⟩ := mem_erase.mp hb
  have bc : b ∉ C := fun h => bn (mem_erase.mpr ⟨by',h⟩)
  have au : a ∈ U := by
    by_contra no
    exact bc (no_exit keep hs ac no bj e)
  have bu : b ∈ U := by
    by_contra no
    apply bc
    rw [component_eq hs ac]
    exact mem_cluster.mpr ⟨bj,(keep _ bj no _ (component_sub hs ac) e.symm).symm⟩
  have ax : a = X := by
    have h : a ∈ C ∩ U := mem_inter.mpr ⟨ac,au⟩
    rw [pair,mem_insert,mem_singleton] at h
    exact h.resolve_right ay
  subst a
  exact ⟨b,mem_erase.mpr ⟨fun h => bc (h.symm ▸ xc),
    mem_inter.mpr ⟨component_adj hc hX (hu bu) e,bu⟩⟩⟩

theorem terminal_exit_pair (bic : Biconnected G J) (keep : Retains G A J U)
    (hu : U ⊆ W) (hw : W ⊆ J) (live : (J \ W).Nonempty) (many : 3 ≤ U.card)
    (two : ∀ x ∈ taken A J U, ∃ y, x ≠ y ∧ cluster A J x ∩ U = {x,y})
    (hc : D ∈ clusters G W) (hit : (D ∩ U).Nonempty) :
    ∃ x ∈ D ∩ taken A J U, ∃ y ∈ D ∩ taken A J U, x ≠ y := by
  obtain ⟨X,hX⟩ := terminal_exit bic keep hu hw live hc hit
  obtain ⟨xd,xt⟩ := mem_inter.mp hX
  have xj := hw (component_sub hc xd)
  obtain ⟨Y,xy,pair⟩ := two X xt
  have ext := exit_exterior bic keep hu hw many hc xd (mem_image_of_mem _ xj) xy pair
  have sub : (D ∩ U).erase X ⊂ J.erase X := by
    refine ⟨erase_subset_erase _ (inter_subset_right.trans (hu.trans hw)),fun h => ?_⟩
    obtain ⟨z,hz⟩ := live
    obtain ⟨zj,zw⟩ := mem_sdiff.mp hz
    have ne : z ≠ X := fun h => zw (h.symm ▸ component_sub hc xd)
    exact zw (component_sub hc (mem_inter.mp (mem_erase.mp (h (mem_erase.mpr ⟨ne,zj⟩))).2).1)
  obtain ⟨a,ha,b,hb,e,bn⟩ := cross_of_connected (bic.erase X xj) sub ext
  obtain ⟨ax,ah⟩ := mem_erase.mp ha
  obtain ⟨ad,au⟩ := mem_inter.mp ah
  obtain ⟨bx,bj⟩ := mem_erase.mp hb
  exact ⟨X,hX,a,mem_inter.mpr ⟨ad,mem_sdiff.mpr ⟨au,fun h =>
    bn (mem_erase.mpr ⟨bx,off_core_edge keep hu hw hc ad h bj e⟩)⟩⟩,ax.symm⟩

end Reservations.Bands.Residual
#print axioms Reservations.Bands.Residual.terminal_exit_pair
