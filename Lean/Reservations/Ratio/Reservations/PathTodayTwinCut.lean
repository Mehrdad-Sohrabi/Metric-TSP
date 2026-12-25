import Reservations.PathTodayTwinSegment
import Reservations.PathTodayIsolateStar

/-!
# §6.7. Cut accounting for the open part of a bridge string

For a set A of ordinary vertices ending just before Z, the expression
twice the mass from Z to A less the exposure of A is bounded by the
excess at Z. This form of the cut can also be added on disjoint sets
before paying the excess at a shared endpoint.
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

def tipCharge (q : Schedule R R.children) (A : Finset (Piece n)) (Z : Piece n) :=
  (∑ W ∈ A, q.bond q.F Z W) - q.edgeExposure A/2

theorem tipCharge_bound (hx : x ∈ subtourLP n) (hj : q.relevant J)
    (hn : 1 ≤ (q.isolates J).card) (hi : I ⊆ J ∩ q.ordinary)
    (hz : Z ∈ J) (ha : Z ∉ q.isolates J) (hzi : Z ∉ I) :
    q.tipCharge I Z ≤ (cutSum x Z-2)/2 := by
  have h := q.blocks.sub _ (mem_filter.mp hj.1).1
  have sub : insert Z I ⊆ q.final := (insert_subset hz (hi.trans inter_subset_left)).trans h
  obtain ⟨W,hw⟩ := card_pos.mp hn
  have ht := mem_sdiff.mp (mem_filter.mp hw).1
  have hh := q.exposure_two hx sub (insert_nonempty _ _) (fun hs =>
    (mem_insert.mp (hs (h ht.1))).elim (fun e => ha (e ▸ hw))
      (fun e => ht.2 (mem_inter.mp (hi e)).2))
  rw [q.bond_ins hzi] at hh
  rw [tipCharge]
  linarith only [hh]

theorem tipCharge_union {K : Finset (Piece n)} (hx : x ∈ subtourLP n) (h : Disjoint I K) :
    q.tipCharge I Z + q.tipCharge K Z ≤ q.tipCharge (I ∪ K) Z := by
  have he (S : Finset (Piece n)) (hs : S ⊆ I ∪ K) :
      (∑ V ∈ S, q.exposureAt (I ∪ K) V) ≤ q.edgeExposure S := by
    refine sum_le_sum fun V _ => sub_le_sub_left ?_ _
    exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => q.bond_nn hx ..
  have hb : q.edgeExposure (I ∪ K) ≤ q.edgeExposure I + q.edgeExposure K := by
    rw [edgeExposure,sum_union h]
    exact add_le_add (he I subset_union_left) (he K subset_union_right)
  rw [tipCharge,tipCharge,tipCharge,sum_union h]
  linarith only [hb]

namespace TwinEnd
variable (a : q.TwinEnd H T J U X) (s : q.TwinSegment J U X Z I)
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

theorem owner_mass (hx : x ∈ subtourLP n) :
    q.reception q.F U ≤ pairSum x U X + (∑ W ∈ q.isolates J, q.bond q.F U W) +
      q.bond q.F U Z + ∑ V ∈ I, q.bond q.F U V := by
  let K := insert X (q.isolates J ∪ insert Z I)
  have hj := q.blocks.sub J (mem_filter.mp a.b.g.rel.1).1
  have hi : q.isolates J ⊆ J := (filter_subset _ _).trans (q.terminal_sub J)
  have hf : K ⊆ q.final :=
    (insert_subset (mem_sdiff.mp a.terminal).1 (union_subset hi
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
    · exact (mem_sdiff.mp a.pole).2 h
    rcases mem_insert.mp h with rfl|h
    · exact s.not_start rfl
    exact (mem_sdiff.mp a.terminal).2 (mem_inter.mp (s.inside h)).2
  unfold K at h
  rw [sum_insert hn,sum_union hd,sum_insert s.right] at h
  linarith only [h,q.bond_le hx q.F U X]

theorem face_bound {B : q.BlockTrees} (hx : x ∈ subtourLP n)
    (hc : B.completionCap J < 1) :
    face x U X ≤ q.loss U + (∑ V ∈ I, q.loss V) + B.completionCap J +
      max 0 (q.tipCharge (insert U I) Z) := by
  have hm := isolate_star_covered hx a.b.g.rel.1 a.owner hc
  have hu := q.ordinary_final (mem_inter.mp a.owner).2
  have he := (q.reception_full U).resolve_right (not_not.mpr hu)
  rw [face,sub_le_comm]
  refine le_min ?_ ?_
  · have h₀ : 0 ≤ B.completionCap J := sum_nonneg fun _ _ => q.cap_nn hx _
    have hl : 0 ≤ ∑ V ∈ I, q.loss V := sum_nonneg fun _ h =>
      q.loss_nn hx (q.ordinary_final (mem_inter.mp (s.inside h)).2)
    linarith only [h₀,hl,q.loss_nn hx hu,le_max_left 0 (q.tipCharge (insert U I) Z)]
  linarith only [he,hm,a.owner_mass s hx,a.edge_mass s hx,
    le_max_right 0 (q.tipCharge (insert U I) Z)]

end TwinEnd
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TwinEnd.face_bound
