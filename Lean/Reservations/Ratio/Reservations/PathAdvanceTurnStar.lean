import Reservations.PathAdvanceFan
import Reservations.PathAdvanceTurnPrice

/-!
# Capped stars with centers at ordinary vertices or poles

The maximum is taken independently for each isolate. No completing
edge can see another chosen leaf except at its own isolated endpoint.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}
variable {B : q.BlockTrees}

theorem chosen_attachments (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks)
    (p : Piece n → Piece n) (hp : ∀ V ∈ I, p V ∈ J \ q.isolates J) (hi : I ⊆ q.isolates J)
    (base : B.heavy J ⊆ H) (sub : H ⊆ q.blockEdges J) (forest : (edgeGraph H).IsAcyclic)
    (free : ∀ V ∈ I, ∀ Z, ¬(q.indexed H).Adj V Z) :
    (∑ e ∈ H \ B.heavy J, q.cap e) + (∑ V ∈ I, min 1 (q.bond q.F (p V) V)) ≤ B.completionCap J := by
  induction I using Finset.induction_on generalizing H with
  | empty =>
    rw [sum_empty,add_zero]
    obtain ⟨Y,hy,hk⟩ := Paths.Graphic.extend ((q.block_sub J).trans q.F_sub) sub forest
    exact (sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff hk Subset.rfl)
      (fun _ _ _ => q.cap_nn hx _)).trans ((B.best _ hj).best Y hy (base.trans hk))
  | @insert V I vn ih =>
    have vi := mem_insert_self V I
    have rem := subset_insert V I
    have reg (W) (hw : W ∈ I) := hp W (rem hw)
    have hu := (mem_sdiff.mp (hp V vi)).1
    have ne (W) (hw : W ∈ I) : W ≠ p V := fun eq =>
      (mem_sdiff.mp (hp V vi)).2 (eq ▸ hi (rem hw))
    have ready (W) (hw : W ∈ I) := free W (rem hw)
    rw [sum_insert vn,bond]
    split
    next edge =>
      have hv := (mem_sdiff.mp (mem_filter.mp (hi vi)).1).1
      have uv := q.strand_at (q.blocks.sub _ hj hu) (q.blocks.sub _ hj hv)
      obtain ⟨miss,sub',acyc⟩ := add_fresh_end hj sub forest hu hv
        (q.indexed_le Subset.rfl edge) (.inr (free V vi))
      have ext := ih reg (rem.trans hi) (base.trans (subset_insert _ _))
        (insert_subset sub' sub) acyc (fun W hw =>
          fresh_after_insert hj hu hv (ready W hw) (ne W hw) (fun e => vn (e ▸ hw)))
      have nn : q.strand (p V) V ∉ B.heavy J := fun h => miss (base h)
      have eq : insert (q.strand (p V) V) H \ B.heavy J =
          insert (q.strand (p V) V) (H \ B.heavy J) := by
        ext e
        simp only [mem_sdiff,mem_insert]
        grind
      rw [eq,sum_insert (show q.strand (p V) V ∉ H \ B.heavy J from
        fun h => miss (mem_sdiff.mp h).1),Schedule.cap,q.oriented_mass uv] at ext
      linarith only [ext]
    rw [min_eq_right zero_le_one,zero_add]
    exact ih reg (rem.trans hi) base sub forest ready


theorem MissBatch.Intervals.turned_completion {M : q.MissBatch (B.heavy J) T J}
    (A : M.Intervals) (hx : x ∈ subtourLP n) :
    (∑ W ∈ q.isolates J, A.totalDue W) ≤ B.completionCap J := by
  have hj := M.path.g.rel.1
  have hb := (mem_filter.mp hj).1
  obtain ⟨U,hu⟩ := M.path.g.rel.2.1
  have ne : (J \ q.isolates J).Nonempty := ⟨U,mem_sdiff.mpr ⟨(mem_inter.mp hu).1,
    fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_inter.mp hu).2⟩⟩
  choose p hp top using fun W => exists_max_image (J \ q.isolates J)
    (fun V => q.bond q.F V W) ne
  have basis := B.basis J hb
  have saved := chosen_attachments (B:=B) hx hb p (fun W _ => hp W) Subset.rfl Subset.rfl
    (basis.sub.trans inter_subset_right) basis.acyclic (fun W hw _ =>
      q.isolate_no_heavy hj basis hw)
  rw [Finset.sdiff_self,sum_empty,zero_add] at saved
  exact le_trans (sum_le_sum fun W hw => A.due_peak hw (q.bond_nn hx ..) (top W)) saved

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.Intervals.turned_completion
