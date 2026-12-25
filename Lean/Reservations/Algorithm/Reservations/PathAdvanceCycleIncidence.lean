import Reservations.PathAdvanceCycleLoose

/-!
# Intermediate circuit weight charged only to retained terminal links

The count over all terminal incidences of H is z + 2(a+k). At any
ordinary vertex with both links retained, every circuit contact is
retained. If it has no terminal contact it cannot own any missed
label. At the open end of a skipped string use the extra ordinary
loss saved in the loose ledger.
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

theorem circuit_rate : HeavyDirections.IncidenceRate 0.1725 0.0783 ∧
    0.1725 ≤ (Paths.Price.w₀:ℝ) ∧ (2*(Column.f:ℝ))*0.1725 ≤ 0.0574 := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
    norm_num [Paths.Price.w₀,Column.k,Column.ded,qE,Paths.Price.qE,Paths.Price.τ,
      Column.cQ,Column.zeta,Column.mu,Column.rho,Column.v,Column.B,Column.h,Column.fH,
      Column.theta,Column.R,Column.f]

def terminalPeers (q : Schedule R R.children) (H : Labels q.final.card)
    (J : Finset (Piece n)) (U : Piece n) := (q.terminals J).filter ((q.indexed H).Adj U)

theorem BranchForest.peers (b : q.BranchForest H T J) :
    (∑ U ∈ J ∩ q.ordinary, (q.terminalPeers H J U).card) ≤
      ∑ V ∈ q.terminals J, q.valence H V := by
  have h (U) : (q.terminalPeers H J U).card =
      ∑ V ∈ q.terminals J, if (q.indexed H).Adj V U then (1:ℕ) else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    congr 1
    ext V
    simp only [terminalPeers,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.symm⟩,fun h => ⟨h.1,h.2.symm⟩⟩
  simp_rw [h]
  rw [sum_comm]
  refine sum_le_sum fun V _ => ?_
  rw [q.neighbor_valence (b.base.sub.trans inter_subset_right),← sum_filter,
    sum_const,smul_eq_mul,mul_one]
  exact card_le_card (filter_subset_filter _ inter_subset_left)

namespace BranchBatch
variable (M : q.BranchBatch H T J) (C : q.CycleSet J)

theorem peer_one (hu : U ∈ C.interior) (no : U ∉ M.loose) :
    1 ≤ (q.terminalPeers H J U).card := by
  have ho : U ∈ M.owners := by
    by_contra hn
    exact no (mem_filter.mpr ⟨C.in_subset hu,.inl hn⟩)
  obtain ⟨e,he⟩ := (mem_filter.mp ho).2
  let a := M.assigned he
  refine card_pos.mpr ⟨M.tip e,mem_filter.mpr ⟨mem_sdiff.mpr
    ⟨(mem_usable.mp a.usable_link).1,?_⟩,a.adj⟩⟩
  intro htip
  have hi : e ∈ q.insideLinks J := by
    refine mem_filter.mpr ⟨M.path.base.sub (mem_sdiff.mp a.edge).1,fun i hi => ?_⟩
    have h' : q.U i ∈ Sym2.map q.U e := Sym2.mem_map.mpr ⟨i,hi,rfl⟩
    rw [a.labelEq,Sym2.mem_iff] at h'
    rcases h' with eq|eq
    · exact eq.symm ▸ (mem_inter.mp a.owner).2
    exact eq.symm ▸ htip
  have hm : e ∈ q.innerMiss H T J := mem_sdiff.mpr
    ⟨mem_inter.mpr ⟨(mem_sdiff.mp a.edge).1,hi⟩,(mem_sdiff.mp a.edge).2⟩
  apply C.no_inner_adj M.path.rel.1 M.path.base M.path.tree M.path.keeps hu a.usable_link
  obtain ⟨i,j,eq₁,eq₂,adj⟩ := a.adj
  have eq : s(i,j) = e := Sym2.map.injective q.U_inj (by
    rw [a.labelEq,← eq₁,← eq₂]
    rfl)
  exact ⟨i,j,eq₁,eq₂,edgeGraph_adj.mpr ⟨eq.symm ▸ hm,adj.ne⟩⟩

theorem retained_peers (hu : U ∈ C.interior) (no : U ∉ M.loose) :
    C.contactEnds U ⊆ q.terminalPeers H J U := by
  have own := C.in_subset hu
  have lo : 2 ≤ q.valence H U := by
    by_contra! h
    exact no (mem_filter.mpr ⟨own,.inr (by omega)⟩)
  rw [q.neighbor_valence (M.path.base.sub.trans inter_subset_right)] at lo
  have hb := q.ordinary_degree (mem_filter.mp M.path.rel.1).1
    (mem_inter.mp own).1 (mem_inter.mp own).2
  have eq : J.filter ((q.indexed H).Adj U) = usable R.graph J U :=
    eq_of_subset_of_card_le (fun V hv => q.basis_core M.path.rel.1 M.path.base
      (mem_filter.mp hv).2) (by omega)
  intro V hv
  exact mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp
    (show V ∈ J.filter ((q.indexed H).Adj U) by
      rw [eq]
      exact C.contactEnds_sub M.path.rel.1 U hv)).2⟩

theorem local_incidence (hx : x ∈ subtourLP n) (hu : U ∈ C.interior) :
    0.1725*(q.loss U + ((C.contactEnds U).card:ℝ)*q.loss U) ≤
      qE*q.loss U + (if U ∈ M.loose then q.loss U else 0) +
      0.0783*((q.terminalPeers H J U).card:ℝ) := by
  have own := C.in_subset hu
  have hf := q.ordinary_final (mem_inter.mp own).2
  have hn := q.loss_nn hx hf
  have b := circuit_rate.1
  have hl : q.loss U ≤ (Column.theta:ℝ) := (mem_filter.mp (mem_inter.mp own).2).2.1
  have hb := q.ordinary_degree (mem_filter.mp M.path.rel.1).1
    (mem_inter.mp own).1 (mem_inter.mp own).2
  have he := (card_le_card (C.contactEnds_sub M.path.rel.1 U)).trans_eq hb
  have h₂ : ((C.contactEnds U).card:ℝ)*q.loss U ≤ 2*q.loss U :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast he) hn
  by_cases loose : U ∈ M.loose
  · rw [ite_eq_left loose]
    linarith only [mul_le_mul_of_nonneg_right b.free hn,h₂,
      Nat.cast_nonneg (α:=ℝ) (q.terminalPeers H J U).card]
  rw [ite_eq_right loose]
  rcases le_or_gt (C.contactEnds U).card 1 with one|two
  · have h₁ : ((C.contactEnds U).card:ℝ)*q.loss U ≤ 1*q.loss U :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast one) hn
    have hp : (1:ℝ) ≤ (q.terminalPeers H J U).card :=
      by exact_mod_cast M.peer_one C hu loose
    linarith only [h₁,hp,b.one,mul_le_mul_of_nonneg_left hl b.one_nn]
  have hp : (2:ℝ) ≤ (q.terminalPeers H J U).card := by
    exact_mod_cast (show 2 ≤ (q.terminalPeers H J U).card from
      Nat.le_trans two (card_le_card (M.retained_peers C hu loose)))
  have hh : 0 ≤ 3*(0.1725:ℝ)-qE := by linarith only [b.one_nn]
  linarith only [h₂,hp,b.two,mul_le_mul_of_nonneg_left hl hh]

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.local_incidence
