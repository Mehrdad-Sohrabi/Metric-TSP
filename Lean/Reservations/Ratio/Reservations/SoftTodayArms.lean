import Reservations.SoftTodayExtremes

/-!
# A successful trial at a terminal of degree at least three

Two ordinary neighbors of such a terminal cannot share a chord. In the
core with the terminal deleted both are leaves, so the third neighbor
can reach the other side of either one. If a trial at the terminal is
blocked by a chord reaching into a second arm of the tree, the trial
on that second arm succeeds by separation.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical SimpleGraph RecursiveTSP.Price.Exposure
set_option maxHeartbeats 3800000
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V}
    {J : Finset V} {u v w p t z : V}

theorem Interior.no_sibling (a : Interior G H J u p t) (b : Biconnected G J)
    (degree : 3 ≤ (usable G J p).card)
    (vp : v ∈ usable G J p) (dv : (usable G J v).card = 2) : ¬ G.Adj u v := by
  intro uv
  let K := core G J
  have pj := (mem_erase.mp a.flip.right.1).2
  have vj : v ∈ J.erase p := mem_erase.mpr ⟨(mem_usable.mp vp).2.1.ne.symm,(mem_usable.mp vp).1⟩
  have pv := usable_symm pj vp
  have uj : u ∈ J.erase p := mem_erase.mpr ⟨a.flip.right.2.ne,a.inside⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((usable G J p \ {u,v}).card) by
    have h₁ := card_sdiff_add_card_inter (usable G J p) {u,v}
    have h₂ := card_le_card (show usable G J p ∩ {u,v} ⊆ ({u,v} : Finset V) from inter_subset_right)
    rw [card_pair uv.ne] at h₂
    omega)
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  simp only [mem_insert,mem_singleton,not_or] at hn
  have py := mem_usable.mp hy
  have yy : y ∈ ((J.erase p).erase v).erase u := mem_erase.mpr
    ⟨hn.1,mem_erase.mpr ⟨hn.2,mem_erase.mpr ⟨py.2.1.ne.symm,py.1⟩⟩⟩
  obtain ⟨r,s,ne,eq⟩ := card_eq_two.mp dv
  have hv : ∃ x, x ≠ p ∧ usable G J v = {p,x} := by
    rw [eq,mem_insert,mem_singleton] at pv
    rcases pv with rfl|rfl
    · exact ⟨_,ne.symm,eq⟩
    exact ⟨_,ne,eq.trans (pair_comm _ _)⟩
  obtain ⟨x,xp,vx⟩ := hv
  have hx : x ∈ usable G J v := by rw [vx];simp
  obtain ⟨xj,xv,_⟩ := mem_usable.mp hx
  have conn : connectedOn K ((J.erase p).erase v) := by
    refine suppress (le_refl K) (b.core_biconnected.erase p pj) (r:=x)
      (mem_erase.mpr ⟨xv.ne.symm,mem_erase.mpr ⟨xp,xj⟩⟩) ?_
    intro i hi vi
    have hi' : i ∈ usable G J v := mem_usable.mpr
      ⟨(mem_erase.mp (mem_erase.mp hi).2).2,vi⟩
    rw [vx,mem_insert,mem_singleton] at hi'
    have eq := hi'.resolve_left (mem_erase.mp (mem_erase.mp hi).2).1
    exact eq ▸ Reachable.refl _
  obtain ⟨i,hi,ui,yi⟩ := neighbor_of_reachable K ((J.erase p).erase v) yy
    (conn _ (mem_erase.mp yy).2 u (mem_erase.mpr ⟨uv.ne,uj⟩))
  have hi' : i ∈ usable G J u := mem_usable.mpr
    ⟨(mem_erase.mp (mem_erase.mp (mem_erase.mp hi).2).2).2,ui⟩
  rw [a.full,mem_insert,mem_singleton] at hi'
  have it := hi'.resolve_left (mem_erase.mp (mem_erase.mp (mem_erase.mp hi).2).2).1
  subst i
  have tv := (mem_erase.mp (mem_erase.mp hi).2).1
  apply chord_separates b a.inside a.full (mem_erase.mp vj).2 uv
    (by simp [a.full,(mem_erase.mp vj).1,tv.symm])
  let A := (J.erase u).erase v
  have mono : ((J.erase p).erase v).erase u ⊆ A := by
    intro i h
    exact mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp h).2).1,
      mem_erase.mpr ⟨(mem_erase.mp h).1,(mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).2⟩⟩
  have pp : p ∈ A := mem_erase.mpr ⟨(mem_erase.mp vj).1.symm,a.flip.right.1⟩
  exact (Adj.reachable (show (remaining G A).Adj p y from ⟨py.2.1,pp,mono yy⟩)).trans
    ((yi.mono (remaining_le core_le _)).mono (remaining_mono _ mono))

theorem arm_reaches (a : Interior G H J v p t) (hc : connectedOn H J)
    (ac : H.IsAcyclic) (pv : H.Adj p v) (hw : w ∈ J.erase v)
    (vw : (remaining H (J.erase p)).Reachable v w) :
    (remaining H (J.erase v)).Reachable t w := by
  have wp : w ≠ p := by
    intro h
    subst w
    have h' := propagate_reachable vw (· ∈ J.erase p) (mem_erase.mpr ⟨pv.ne.symm,a.inside⟩)
      (fun _ _ _ e => e.2.2)
    exact (mem_erase.mp h').1 rfl
  exact (a.either hc hw).resolve_left fun pw => alone_side ac pv.symm vw pw hw wp

theorem Interior.arm_test (a : Interior G H J v p t) (b : Biconnected G J)
    (sub : H ≤ G) (hc : connectedOn H J) (ac : H.IsAcyclic)
    (pv : H.Adj p v) (hu : u ∈ J) (pu : H.Adj p u)
    (uv : u ≠ v) (no : ¬ G.Adj u v) (uw : G.Adj u w)
    (hw : w ∈ J.erase v) (vw : (remaining H (J.erase p)).Reachable v w) :
    Testable G H J v p t := by
  have tw := arm_reaches a hc ac pv hw vw
  intro z hz vz zp
  by_contra tz
  have uz : u ≠ z := fun eq => no (eq.symm ▸ vz.symm)
  let L := (J.erase v).erase z
  have avoid (i) (hi : i ∈ J.erase v)
      (ti : (remaining H (J.erase v)).Reachable t i) : i ∈ L :=
    mem_erase.mpr ⟨fun eq => tz (eq ▸ ti),hi⟩
  have reach := propagate_reachable tw (fun i => (remaining H (J.erase v)).Reachable t i ∧
      (remaining G L).Reachable t i) ⟨Reachable.refl _,Reachable.refl _⟩ (by
    rintro i j ⟨ti,ti'⟩ e
    have tj := ti.trans e.reachable
    exact ⟨tj,ti'.trans (Adj.reachable (show (remaining G L).Adj i j from
      ⟨sub e.1,avoid i e.2.1 ti,avoid j e.2.2 tj⟩))⟩)
  have pp : p ∈ L := mem_erase.mpr ⟨zp.symm,a.flip.right.1⟩
  have uu : u ∈ L := mem_erase.mpr ⟨uz,mem_erase.mpr ⟨uv,hu⟩⟩
  have zt : z ≠ t := fun eq => tz (eq ▸ Reachable.refl _)
  apply chord_separates b a.inside a.full hz vz (by simp [a.full,zp,zt])
  exact (Adj.reachable (show (remaining G L).Adj p u from ⟨sub pu,pp,uu⟩)).trans
    ((Adj.reachable (show (remaining G L).Adj u w from ⟨uw,uu,avoid _ hw tw⟩)).trans reach.2.symm)

end Reservations.Bands.Residual
#print axioms Reservations.Bands.Residual.Interior.no_sibling
#print axioms Reservations.Bands.Residual.Interior.arm_test
