import Reservations.PathTodayTwinCut

/-!
# §6.7. A shared far end is paid once

For segments pointing to the same endpoint the interiors are disjoint.
Indeed an intersection would be closed after deleting that endpoint,
since neither owner is interior to the other segment. This contradicts
biconnectivity. The joint cut then bounds the sum of positive charges.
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

variable {K : Finset (Piece n)}

def tipDebit (q : Schedule R R.children) (A : Finset (Piece n)) (Z : Piece n) :=
  min (Paths.Price.eps:ℝ) (((Paths.Price.eps:ℝ)/Column.f)*max 0 (q.tipCharge A Z))

namespace TwinEnd
variable (a : q.TwinEnd H T J U X) (s : q.TwinSegment J U X Z I)
  (b : q.TwinEnd H T J V Y) (t : q.TwinSegment J V Y Z K)
include a s

theorem debit_unit (hx : x ∈ subtourLP n) : q.tipDebit (insert U I) Z ≤ unitVa x Z := by
  rw [tipDebit,unitVa]
  have he := R.child_excess hx (q.final_sub (q.blocks.sub _ (mem_filter.mp a.b.g.rel.1).1 s.tip))
  apply min_le_min le_rfl
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (max_le (div_nonneg he (by norm_num)) (a.charge_le s hx))
    (by norm_num [Paths.Price.eps,Column.f])

include b t

theorem disjoint_at (hne : U ≠ V) : Disjoint (insert U I) (insert V K) := by
  have hj := a.b.g.rel.1
  have hb := (mem_filter.mp hj).1
  have hu := a.not_inside b t
  have hv := b.not_inside a s
  refine disjoint_left.mpr fun W hw hw' => ?_
  rcases mem_insert.mp hw with rfl|hi
  · exact (mem_insert.mp hw').elim hne hu
  rcases mem_insert.mp hw' with rfl|hk
  · exact hv hi
  have hw : W ∈ J.erase Z := mem_erase.mpr ⟨fun h => s.right (h ▸ hi),(mem_inter.mp (s.inside hi)).1⟩
  have hU : U ∈ J.erase Z := mem_erase.mpr ⟨s.different,(mem_inter.mp a.owner).1⟩
  have hr := (mem_filter.mp hj).2.erase Z s.tip W hw U hU
  have h : U ∈ I ∧ U ∈ K := by
    refine propagate_reachable hr (fun P => P ∈ I ∧ P ∈ K) ⟨hi,hk⟩ ?_
    intro P Q hp he
    have hh : Q ∈ q.neighbors P :=
      mem_filter.mpr ⟨q.blocks.sub _ hb (mem_erase.mp he.2.2).2,he.1⟩
    have hq := (mem_erase.mp he.2.2).1
    have hi' := mem_insert.mp (s.closed P hp.1 hh)
    have hk' := mem_insert.mp (t.closed P hp.2 hh)
    rcases hi' with rfl|hm
    · exact (hk'.elim hne (fun h => hu ((mem_insert.mp h).resolve_left hq))).elim
    have hi'' := (mem_insert.mp hm).resolve_left hq
    exact ⟨hi'',(mem_insert.mp (hk'.resolve_left (fun e => hv (e ▸ hi'')))).resolve_left hq⟩
  exact s.left h.1

theorem common_charge (hx : x ∈ subtourLP n) (hne : U ≠ V) :
    max 0 (q.tipCharge (insert U I) Z) + max 0 (q.tipCharge (insert V K) Z) ≤
      (cutSum x Z-2)/2 := by
  have h₀ := tipCharge_union (q:=q) (Z:=Z) hx (a.disjoint_at s b t hne)
  have h₁ := tipCharge_bound hx a.b.g.rel ((by decide : 1 ≤ 2).trans a.b.g.many)
    (union_subset (insert_subset a.owner s.inside) (insert_subset b.owner t.inside))
    s.tip s.apart (fun h => (mem_union.mp h).elim
      (fun h => (mem_insert.mp h).elim s.different.symm s.right)
      (fun h => (mem_insert.mp h).elim t.different.symm t.right))
  have he := R.child_excess hx (q.final_sub (q.blocks.sub _ (mem_filter.mp a.b.g.rel.1).1 s.tip))
  rcases le_total 0 (q.tipCharge (insert U I) Z) with hu|hu
  · rw [max_eq_right hu]
    rcases le_total 0 (q.tipCharge (insert V K) Z) with hv|hv
    · rw [max_eq_right hv]
      exact h₀.trans h₁
    rw [max_eq_left hv,add_zero]
    exact a.charge_le s hx
  rw [max_eq_left hu,zero_add]
  exact max_le (div_nonneg he (by norm_num)) (b.charge_le t hx)

theorem common_debit (hx : x ∈ subtourLP n) (hne : U ≠ V) (hxy : X ≠ Y) :
    q.tipDebit (insert U I) Z + q.tipDebit (insert V K) Z ≤ unitVa x Z := by
  have hz : Z ∈ q.ordinary := by
    by_contra hn
    have hp : Z ∈ q.twoTerminals J := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨s.tip,hn⟩,s.apart⟩
    exact t.not_start (a.b.g.distinct a.pole hp b.pole s.not_start hxy.symm)
  obtain ⟨_,_,_,_,hy,_⟩ := mem_filter.mp (mem_filter.mp hz).1
  have he : cutSum x Z - 2 ≤ (Column.y:ℝ) := hy
  have hn : 0 ≤ (Paths.Price.eps:ℝ)/Column.f := by norm_num [Paths.Price.eps,Column.f]
  have hi : ((Paths.Price.eps:ℝ)/Column.f)*(cutSum x Z-2)/2 ≤ Paths.Price.eps := by
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hn)
      (by norm_num : (0:ℝ) ≤ 2)) ?_
    norm_num [Paths.Price.eps,Column.y,Column.f]
  rw [unitVa,min_eq_right hi,mul_div_assoc,tipDebit,tipDebit]
  exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans
    ((mul_add _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left (a.common_charge s b t hx hne) hn))

omit b t in
theorem debit_sum (b : q.TwinEnd H T J V Y) (t : q.TwinSegment J V Y W K)
    (hx : x ∈ subtourLP n) (hne : U ≠ V) (hxy : X ≠ Y) :
    q.tipDebit (insert U I) Z + q.tipDebit (insert V K) W ≤ q.bridgeCreditAt J := by
  rw [bridgeCreditAt,ite_eq_left (show q.relevant J ∧ q.cycles J = 0 from ⟨a.b.g.rel,a.b.zero⟩)]
  have hn (C) (hc : C ∈ J) := q.unitVa_nn_at hx (q.blocks.sub _ (mem_filter.mp a.b.g.rel.1).1 hc)
  by_cases e : Z = W
  · subst W
    exact (a.common_debit s b t hx hne hxy).trans (single_le_sum (f:=unitVa x) hn s.tip)
  have hs := sum_le_sum_of_subset_of_nonneg (insert_subset s.tip (singleton_subset_iff.mpr t.tip))
    (f:=unitVa x) (fun _ h _ => hn _ h)
  rw [sum_pair e] at hs
  exact (add_le_add (a.debit_unit s hx) (b.debit_unit t hx)).trans hs

end TwinEnd
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TwinEnd.debit_sum
