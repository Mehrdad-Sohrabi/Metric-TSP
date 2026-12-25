import Reservations.PathAdvanceTraceBoundary

/-!
# The actual cut estimate for an unobstructed trace

Both orientations admit the same clipped face estimate. Only bounding
the surcharge at the far end needs positive isolate count.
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

namespace TraceDirection
variable (a : q.TraceDirection H T J U X) (s : q.TwinSegment J U X Z I)
include a s

theorem tip_hit :
    ∃ W ∈ insert U I, (core R.graph J).Adj W Z := by
  obtain ⟨Y,j,adj⟩ := a.b.other a.full a.adj
  have hu := mem_inter.mp a.owner
  have hj := a.b.rel.1
  have hy := q.basis_core hj a.b.base adj
  have hn := q.usable_neighbors (q.blocks.sub _ (mem_filter.mp hj).1) _ hy
  have hz : Y ∈ insert Z I :=
    (mem_union.mp ((mem_insert.mp (s.hits hn)).resolve_left j.different.symm)).resolve_left
      (fun hi => disjoint_left.mp (mem_filter.mp hi).2 (usable_symm hu.1 hy) hu.2)
  rcases mem_insert.mp hz with eq|hm
  · exact ⟨U,mem_insert_self _ _,eq ▸ (mem_usable.mp hy).2⟩
  have sub : I ⊂ J.erase U := by
    refine ⟨fun V hv => mem_erase.mpr ⟨fun h => s.left (h ▸ hv),(mem_inter.mp (s.inside hv)).1⟩,
      fun h => s.right (h (mem_erase.mpr ⟨s.different.symm,s.tip⟩))⟩
  obtain ⟨W,hw,V,hv,edge,hno⟩ := cross_of_connected
    ((mem_filter.mp hj).2.core_biconnected.erase U hu.1) sub ⟨Y,hm⟩
  have hin : V ∈ q.neighbors W :=
    mem_filter.mpr ⟨q.blocks.sub _ (mem_filter.mp hj).1 (mem_erase.mp hv).2,edge.1⟩
  have eq := (mem_insert.mp ((mem_insert.mp (s.closed W hw hin)).resolve_left
    (mem_erase.mp hv).1)).resolve_right hno
  exact ⟨W,mem_insert_of_mem hw,eq ▸ edge⟩

theorem charge_le (hm : 1 ≤ (q.isolates J).card) (hx : x ∈ subtourLP n) :
    q.tipCharge (insert U I) Z ≤ (cutSum x Z-2)/2 :=
  tipCharge_bound hx a.b.rel hm
    (insert_subset a.owner s.inside) s.tip s.apart
    (fun h => (mem_insert.mp h).elim s.different.symm s.right)

theorem edge_mass (hx : x ∈ subtourLP n) :
    (∑ V ∈ I, q.bond q.F U V) + q.bond q.F U Z ≤
      1+(cutSum x U-2)+(∑ V ∈ I, q.loss V) + q.tipCharge (insert U I) Z := by
  have hj := q.blocks.sub J (mem_filter.mp a.b.rel.1).1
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
  have hj := q.blocks.sub J (mem_filter.mp a.b.rel.1).1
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
    · exact q.isolate_no_heavy a.b.rel.1 a.b.base h a.adj.symm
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

theorem debit_unit (hm : 1 ≤ (q.isolates J).card) (hx : x ∈ subtourLP n) : q.tipDebit (insert U I) Z ≤ unitVa x Z := by
  rw [tipDebit,unitVa]
  have he := R.child_excess hx (q.final_sub (q.blocks.sub _ (mem_filter.mp a.b.rel.1).1 s.tip))
  apply min_le_min le_rfl
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (max_le (div_nonneg he (by norm_num)) (a.charge_le s hm hx))
    (by norm_num [Paths.Price.eps,Column.f])

end TraceDirection
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TraceDirection.face_bound
#print axioms Reservations.Bands.Region.Schedule.TraceDirection.debit_unit
