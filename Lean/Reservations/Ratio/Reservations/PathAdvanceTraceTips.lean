import Reservations.PathAdvanceTraceCut

/-!
# Sharing the far tip in a block with no heavy cycle

After endpoint stops, a terminal has a unique usable ordinary neighbor.
Two intervals routed to the same ordinary tip pay one unit of bridge credit.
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

theorem BranchForest.unblocked_end (b : q.BranchForest H T J) (zero : q.cycles J = 0)
    (good : ¬q.barrier H T J Z) (ht : Z ∈ q.terminals J) (hu : U ∈ J ∩ q.ordinary)
    (hv : V ∈ J ∩ q.ordinary) (uz : (core R.graph J).Adj U Z)
    (vz : (core R.graph J).Adj V Z) : U = V := by
  have basis : H = q.heavyPool J := by
    have h := q.cycles_eq b.rel b.base
    rw [zero,zero_add] at h
    exact eq_of_subset_of_card_le b.base.sub h.ge
  have hit (P) (hp : P ∈ J ∩ q.ordinary) (pz : (core R.graph J).Adj P Z) :
      (q.indexed H).Adj Z P := by
    rw [basis]
    exact (q.ordinary_link b.rel.1 (mem_inter.mp hp).1 (mem_inter.mp hp).2
      (mem_usable.mpr ⟨(mem_sdiff.mp ht).1,pz⟩)).symm
  by_contra ne
  apply good
  refine .inr ⟨ht,?_⟩
  rw [q.neighbor_valence (b.base.sub.trans inter_subset_right)]
  exact one_lt_card.mpr ⟨U,mem_filter.mpr ⟨(mem_inter.mp hu).1,hit U hu uz⟩,V,
    mem_filter.mpr ⟨(mem_inter.mp hv).1,hit V hv vz⟩,ne⟩

namespace TraceDirection
variable {A : Finset (Piece n)}
variable (a : q.TraceDirection H T J U X) (s : q.TwinSegment J U X Z I)
    (b : q.TraceDirection H T J V Y) (t : q.TwinSegment J V Y Z A)
include a s b t

theorem disjoint_at (hne : U ≠ V) (hu : U ∉ A) (hv : V ∉ I) : Disjoint (insert U I) (insert V A) := by
  have hj := a.b.rel.1
  have hb := (mem_filter.mp hj).1
  refine disjoint_left.mpr fun W hw hw' => ?_
  rcases mem_insert.mp hw with rfl|hi
  · exact (mem_insert.mp hw').elim hne hu
  rcases mem_insert.mp hw' with rfl|hk
  · exact hv hi
  have hw : W ∈ J.erase Z := mem_erase.mpr ⟨fun h => s.right (h ▸ hi),(mem_inter.mp (s.inside hi)).1⟩
  have hU : U ∈ J.erase Z := mem_erase.mpr ⟨s.different,(mem_inter.mp a.owner).1⟩
  have hr := (mem_filter.mp hj).2.erase Z s.tip W hw U hU
  have h : U ∈ I ∧ U ∈ A := by
    refine propagate_reachable hr (fun P => P ∈ I ∧ P ∈ A) ⟨hi,hk⟩ ?_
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

theorem common_charge (hx : x ∈ subtourLP n) (hm : 1 ≤ (q.isolates J).card)
    (hd : Disjoint (insert U I) (insert V A)) :
    max 0 (q.tipCharge (insert U I) Z) + max 0 (q.tipCharge (insert V A) Z) ≤
      (cutSum x Z-2)/2 := by
  have h₀ := tipCharge_union (q:=q) (Z:=Z) hx hd
  have h₁ := tipCharge_bound hx a.b.rel hm
    (union_subset (insert_subset a.owner s.inside) (insert_subset b.owner t.inside))
    s.tip s.apart (fun h => (mem_union.mp h).elim
      (fun h => (mem_insert.mp h).elim s.different.symm s.right)
      (fun h => (mem_insert.mp h).elim t.different.symm t.right))
  have he := R.child_excess hx (q.final_sub (q.blocks.sub _ (mem_filter.mp a.b.rel.1).1 s.tip))
  rcases le_total 0 (q.tipCharge (insert U I) Z) with hu|hu
  · rw [max_eq_right hu]
    rcases le_total 0 (q.tipCharge (insert V A) Z) with hv|hv
    · rw [max_eq_right hv]
      exact h₀.trans h₁
    rw [max_eq_left hv,add_zero]
    exact a.charge_le s hm hx
  rw [max_eq_left hu,zero_add]
  exact max_le (div_nonneg he (by norm_num)) (b.charge_le t hm hx)

theorem common_debit (zero : q.cycles J = 0) (good : ¬q.barrier H T J Z)
    (hx : x ∈ subtourLP n) (hm : 1 ≤ (q.isolates J).card)
    (hd : Disjoint (insert U I) (insert V A)) :
    q.tipDebit (insert U I) Z + q.tipDebit (insert V A) Z ≤ unitVa x Z := by
  have hz : Z ∈ q.ordinary := by
    by_contra hn
    have ht : Z ∈ q.terminals J := mem_sdiff.mpr ⟨s.tip,hn⟩
    obtain ⟨C,hc,hcz⟩ := a.tip_hit s
    obtain ⟨D,hd',hdz⟩ := b.tip_hit t
    have hh := (insert_subset a.owner s.inside) hc
    have hk := (insert_subset b.owner t.inside) hd'
    have eq := a.b.unblocked_end zero good ht hh hk hcz hdz
    exact disjoint_left.mp hd hc (eq ▸ hd')
  obtain ⟨_,_,_,_,hy,_⟩ := mem_filter.mp (mem_filter.mp hz).1
  have he : cutSum x Z - 2 ≤ (Column.y:ℝ) := hy
  have hn : 0 ≤ (Paths.Price.eps:ℝ)/Column.f := by norm_num [Paths.Price.eps,Column.f]
  have hi : ((Paths.Price.eps:ℝ)/Column.f)*(cutSum x Z-2)/2 ≤ Paths.Price.eps := by
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hn)
      (by norm_num : (0:ℝ) ≤ 2)) ?_
    norm_num [Paths.Price.eps,Column.y,Column.f]
  rw [unitVa,min_eq_right hi,mul_div_assoc,tipDebit,tipDebit]
  exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans
    ((mul_add _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left (a.common_charge s b t hx hm hd) hn))

end TraceDirection
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TraceDirection.common_debit
