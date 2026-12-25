import Reservations.PathAdvanceStar
import Reservations.PathAdvanceTerminalCuts

/-!
# Completion with a prescribed edge followed by a fan

The center can be any block vertex, including another isolate.
A fan from it to fresh vertices still gives a forest after the
core and the prescribed edge have been retained.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X : Piece n}
  {H T : Labels q.final.card} {B : q.BlockTrees}


theorem fresh_after_insert (hj : J ∈ q.blocks.blocks)
    (hu : U ∈ J) (hv : V ∈ J)
    (free : ∀ Z, ¬(q.indexed H).Adj W Z) (uw : W ≠ U) (vw : W ≠ V) :
    ∀ Z, ¬(q.indexed (insert (q.strand U V) H)).Adj W Z := by
  intro Z adj
  obtain ⟨a,b,rfl,rfl,ha⟩ := adj
  rcases mem_insert.mp (edgeGraph_adj.mp ha).1 with e|e
  · have eq := congrArg (Sym2.map q.U) e
    rw [q.strand_at (q.blocks.sub _ hj hu) (q.blocks.sub _ hj hv),Sym2.map_mk] at eq
    rcases Sym2.eq_iff.mp eq with h|h
    · exact uw h.1
    exact vw h.1
  exact free _ (q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨e,ha.ne⟩))

theorem fan_attached (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks)
    (hu : U ∈ J) (hne : U ∉ I) (hi : I ⊆ J)
    (base : B.heavy J ⊆ H) (sub : H ⊆ q.blockEdges J) (forest : (edgeGraph H).IsAcyclic)
    (free : ∀ V ∈ I, ∀ Z, ¬(q.indexed H).Adj V Z) :
    (∑ e ∈ H \ B.heavy J, q.cap e) + (∑ V ∈ I, min 1 (q.bond q.F U V)) ≤ B.completionCap J := by
  induction I using Finset.induction_on generalizing H with
  | empty =>
    rw [sum_empty,add_zero]
    obtain ⟨Y,hy,hk⟩ := Paths.Graphic.extend ((q.block_sub J).trans q.F_sub) sub forest
    exact (sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff hk Subset.rfl)
      (fun _ _ _ => q.cap_nn hx _)).trans ((B.best _ hj).best Y hy (base.trans hk))
  | @insert V I vn ih =>
    have vi := mem_insert_self V I
    have rem := subset_insert V I
    have nc := mt (fun h => rem h) hne
    have ready (W) (hw : W ∈ I) := free W (rem hw)
    rw [sum_insert vn,bond]
    split
    next edge =>
      have hv := hi vi
      have uv := q.strand_at (q.blocks.sub _ hj hu) (q.blocks.sub _ hj hv)
      obtain ⟨miss,sub',acyc⟩ := add_fresh_end hj sub forest hu hv
        (q.indexed_le Subset.rfl edge) (.inr (free V vi))
      have ext := ih nc (rem.trans hi) (base.trans (subset_insert _ _))
        (insert_subset sub' sub) acyc (fun W hw =>
          fresh_after_insert hj hu hv (ready W hw) (fun e => nc (e ▸ hw)) (fun e => vn (e ▸ hw)))
      have nn : q.strand U V ∉ B.heavy J := fun h => miss (base h)
      have eq : insert (q.strand U V) H \ B.heavy J =
          insert (q.strand U V) (H \ B.heavy J) := by
        ext e
        simp only [mem_sdiff,mem_insert]
        grind
      rw [eq,sum_insert (show q.strand U V ∉ H \ B.heavy J from
        fun h => miss (mem_sdiff.mp h).1),Schedule.cap,q.oriented_mass uv] at ext
      linarith only [ext]
    rw [min_eq_right zero_le_one,zero_add]
    exact ih nc (rem.trans hi) base sub forest ready

theorem fan_after_edge (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hw : W ∈ q.isolates J) (hu : U ∈ J ∩ q.ordinary) (edge : W ∈ q.neighbors U)
    (hi : I ⊆ (q.isolates J).erase W)
    (hc : B.completionCap J < 1) (hv : V ∈ J) :
    q.bond q.F U W + (∑ Y ∈ I, q.bond q.F V Y) ≤ B.completionCap J := by
  have hb := (mem_filter.mp hj).1
  have hh := B.basis J hb
  have hsub := hh.sub.trans inter_subset_right
  have Uj := (mem_inter.mp hu).1
  have Wj := (mem_sdiff.mp (mem_filter.mp hw).1).1
  have free (Y) (hy : Y ∈ q.isolates J) : ∀ Z, ¬(q.indexed (B.heavy J)).Adj Y Z :=
    fun _ => q.isolate_no_heavy hj hh hy
  have uw := q.strand_at (q.blocks.sub _ hb Uj) (q.blocks.sub _ hb Wj)
  obtain ⟨miss,sub',acyc⟩ := add_fresh_end hb hsub hh.acyclic Uj Wj
    (q.neighbors_mem edge).2 (.inr (free W hw))
  have fresh (Y) (hy : Y ∈ I) : ∀ Z,
      ¬(q.indexed (insert (q.strand U W) (B.heavy J))).Adj Y Z := by
    obtain ⟨ne,hy⟩ := mem_erase.mp (hi hy)
    exact fresh_after_insert hb Uj Wj (free _ hy) (fun e =>
      (mem_sdiff.mp (mem_filter.mp hy).1).2 (e.symm ▸ (mem_inter.mp hu).2)) ne
  have small : I ⊆ J := fun _ h => (mem_sdiff.mp (mem_filter.mp (mem_erase.mp (hi h)).2).1).1
  have star := fan_attached hx hb hv (notMem_erase V I) ((erase_subset V I).trans small)
    (B:=B) (subset_insert _ _) (insert_subset sub' hsub) acyc
    (fun _ h => fresh _ (mem_erase.mp h).2)
  have one : insert (q.strand U W) (B.heavy J) \ B.heavy J = {q.strand U W} := by
    ext e
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind
  have edge' : (q.indexed q.F).Adj U W := by
    obtain ⟨i,rfl⟩ := q.U_onto (q.blocks.sub _ hb Uj)
    obtain ⟨j,rfl⟩ := q.U_onto (q.blocks.sub _ hb Wj)
    exact q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨q.mem_F.mpr (q.neighbors_mem edge).2,
      fun e => (q.neighbors_mem edge).2.ne (congrArg q.U e)⟩)
  have price : pairSum x U W = q.bond q.F U W := (ite_eq_left edge').symm
  rw [one,sum_singleton,Schedule.cap,q.oriented_mass uw,price] at star
  have nn (Y) : 0 ≤ min 1 (q.bond q.F V Y) := le_min zero_le_one (q.bond_nn hx ..)
  have first : min 1 (q.bond q.F U W) < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (sum_nonneg fun _ _ => nn _)) (star.trans_lt hc)
  have row (Y) (hy : Y ∈ I.erase V) : min 1 (q.bond q.F V Y) = q.bond q.F V Y := by
    have lt : min 1 (q.bond q.F V Y) < 1 := lt_of_le_of_lt
      ((single_le_sum (f:=fun Z => min 1 (q.bond q.F V Z)) (fun _ _ => nn _) hy).trans
        (le_add_of_nonneg_left (le_min zero_le_one (q.bond_nn hx ..)))) (star.trans_lt hc)
    exact min_eq_right (lt_of_not_ge fun h => lt.not_ge (le_min le_rfl h)).le
  have same : (∑ Y ∈ I.erase V, q.bond q.F V Y) = ∑ Y ∈ I, q.bond q.F V Y := by
    refine sum_subset (erase_subset _ _) fun Y hy hn => ?_
    have eq : Y = V := by_contra fun e => hn (mem_erase.mpr ⟨e,hy⟩)
    subst Y
    exact ite_eq_right (fun h => h.ne rfl)
  rw [min_eq_right (lt_of_not_ge fun h => first.not_ge (le_min le_rfl h)).le,
    sum_congr rfl row,same] at star
  exact star

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.fan_after_edge
