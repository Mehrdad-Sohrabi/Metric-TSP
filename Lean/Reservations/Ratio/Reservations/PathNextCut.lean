import Reservations.PathNextSegment

/-!
# §6.7. The cut paid by one failed internal link

The owner need no longer be adjacent to a pole. Record its actual
isolate mass separately so that terms from several such links can be
added before using a spanning-forest bound.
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


def isolateMass (q : Schedule R R.children) (J : Finset (Piece n)) (U : Piece n) :=
  ∑ W ∈ q.isolates J, q.bond q.F U W

theorem isolateMass_nn (hx : x ∈ subtourLP n) :
    0 ≤ q.isolateMass J U := sum_nonneg fun _ _ => q.bond_nn hx ..

namespace ArrowMiss
variable (a : q.ArrowMiss H T J e U X) (s : q.TwinSegment J U X Z I)
include a s

theorem charge_le (hx : x ∈ subtourLP n) :
    q.tipCharge (insert U I) Z ≤ (cutSum x Z-2)/2 :=
  tipCharge_bound hx a.b.g.rel ((by decide : 1 ≤ 2).trans a.b.g.many)
    (insert_subset a.owner s.inside) s.tip s.apart
    (fun h => (mem_insert.mp h).elim s.different.symm s.right)

theorem edge_mass (hx : x ∈ subtourLP n) :
    (∑ V ∈ I, q.bond q.F U V) + q.bond q.F U Z ≤
      1+(cutSum x U-2)+(∑ V ∈ I, q.loss V) + q.tipCharge (insert U I) Z := by
  have hj := q.blocks.sub J (mem_filter.mp a.b.g.rel.1).1
  have hu := (mem_inter.mp a.owner).1
  have hu' : U ∉ insert Z I := fun h => (mem_insert.mp h).elim s.different s.left
  have hf : insert U (insert Z I) ⊆ q.final :=
    (insert_subset hu (insert_subset s.tip (s.inside.trans inter_subset_left))).trans hj
  have eq (V) (hv : V ∈ I) : q.exposureAt I V =
      q.loss V + q.bond q.F U V + q.bond q.F Z V := by
    have he := q.exposure_closed hf (mem_insert_of_mem (mem_insert_of_mem hv)) (s.closed V hv)
    rw [exposureAt,sum_insert hu',sum_insert s.right,q.bond_rev q.F V U,q.bond_rev q.F V Z] at he
    rw [exposureAt]
    linarith only [he]
  have h₀ : q.edgeExposure I =
      (∑ V ∈ I, q.loss V) + (∑ V ∈ I, q.bond q.F U V) + ∑ V ∈ I, q.bond q.F Z V := by
    rw [edgeExposure,sum_congr rfl eq,sum_add_distrib,sum_add_distrib]
  have hv : insert U I ⊆ q.final := (insert_subset hu (s.inside.trans inter_subset_left)).trans hj
  have h₁ := q.exposure_two hx hv (insert_nonempty _ _) (fun h =>
    (mem_insert.mp (h (hj s.tip))).elim s.different.symm s.right)
  rw [q.bond_ins s.left] at h₁
  rw [tipCharge,q.bond_ins s.left,sum_insert s.left,q.bond_rev q.F Z U]
  linarith only [h₀,h₁]

theorem owner_mass (hnx : X ∉ I) (hx : x ∈ subtourLP n) :
    q.reception q.F U ≤ pairSum x U X + (∑ W ∈ q.isolates J, q.bond q.F U W) +
      q.bond q.F U Z + ∑ V ∈ I, q.bond q.F U V := by
  let K := insert X (q.isolates J ∪ insert Z I)
  have hj := q.blocks.sub J (mem_filter.mp a.b.g.rel.1).1
  have hi : q.isolates J ⊆ J := (filter_subset _ _).trans (q.terminal_sub J)
  have hf : K ⊆ q.final :=
    (insert_subset (mem_usable.mp a.usable_link).1 (union_subset hi
      (insert_subset s.tip (s.inside.trans inter_subset_left)))).trans hj
  have h : (∑ V ∈ K, q.bond q.F U V) = q.reception q.F U := by
    refine sum_subset hf fun V hv hn => ?_
    exact ite_eq_right (fun ha => hn (s.hits (mem_filter.mpr ⟨hv,q.indexed_le Subset.rfl ha⟩)))
  have hd : Disjoint (q.isolates J) (insert Z I) := by
    refine disjoint_left.mpr fun W hw hw' => ?_
    rcases mem_insert.mp hw' with rfl|hw'
    · exact s.apart hw
    exact (mem_sdiff.mp (mem_filter.mp hw).1).2 (mem_inter.mp (s.inside hw')).2
  have hn : X ∉ q.isolates J ∪ insert Z I := by
    intro he
    rcases mem_union.mp he with h|h
    · exact q.isolate_no_heavy a.b.g.rel.1 a.b.base h a.adj.symm
    rcases mem_insert.mp h with rfl|h
    · exact s.not_start rfl
    exact hnx h
  unfold K at h
  rw [sum_insert hn,sum_union hd,sum_insert s.right] at h
  linarith only [h,q.bond_le hx q.F U X]

theorem face_bound (hnx : X ∉ I) (hx : x ∈ subtourLP n) :
    face x U X ≤ q.loss U + (∑ V ∈ I, q.loss V) + q.isolateMass J U +
      max 0 (q.tipCharge (insert U I) Z) := by
  have hu := q.ordinary_final (mem_inter.mp a.owner).2
  have he := (q.reception_full U).resolve_right (not_not.mpr hu)
  rw [face,sub_le_comm]
  refine le_min ?_ ?_
  · have hl : 0 ≤ ∑ V ∈ I, q.loss V := sum_nonneg fun _ h =>
      q.loss_nn hx (q.ordinary_final (mem_inter.mp (s.inside h)).2)
    linarith only [isolateMass_nn (q:=q) (J:=J) (U:=U) hx,hl,q.loss_nn hx hu,
      le_max_left 0 (q.tipCharge (insert U I) Z)]
  rw [isolateMass]
  linarith only [he,a.owner_mass s hnx hx,a.edge_mass s hx,
    le_max_right 0 (q.tipCharge (insert U I) Z)]

theorem flat_allocate (hnx : X ∉ I) (hx : x ∈ subtourLP n) (hq : q.Full) :
    face x U X-surcharge x X-q.loss U+Paths.Global.T*(Column.f:ℝ) ≤
      ((Column.R:ℝ)-1) + ((∑ V ∈ I, q.loss V)+q.isolateMass J U)/2 +
        q.tipDebit (insert U I) Z := by
  refine tip_flat ?_ ?_ ?_
  · exact add_nonneg (sum_nonneg fun _ h =>
      q.loss_nn hx (q.ordinary_final (mem_inter.mp (s.inside h)).2)) (isolateMass_nn hx)
  · linarith only [q.raw_deficit hx hq a.b.g.rel.1 a.owner a.usable_link]
  linarith only [a.face_bound s hnx hx,surcharge_nn (x:=x) X]

end ArrowMiss
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.ArrowMiss.flat_allocate
