import Reservations.BlockDeletion

/-!
# Incident stars in inactive blocks

If the optimal capped sum is below one then the cap is inactive on
every edge. Each incident star can be extended, giving an inequality
for the full (uncapped) mass after summing over the vertices.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Paths.Graphic
set_option maxHeartbeats 2000000

open SimpleGraph in
theorem Paths.Graphic.acyclic_star {m : ℕ} {F : Labels m} (r : Fin m)
    (h : ∀ e ∈ F, r ∈ e) : (edgeGraph F).IsAcyclic := by
    have leaf (j : Fin m) (hj : r ≠ j) : (edgeGraph F).IsBridge s(r,j) := by
      apply isBridge_iff.mpr
      apply not_reachable_of_neighborSet_right_eq_empty hj
      apply Set.eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨ha,hne⟩ := deleteEdges_adj.mp hi
      have hr := (Sym2.mem_iff.mp (h _ (edgeGraph_adj.mp ha).1)).resolve_left hj
      apply hne
      subst i
      rw [Sym2.eq_swap]
      exact Set.mem_singleton _
    apply isAcyclic_iff_forall_adj_isBridge.mpr
    intro i j hij
    rcases Sym2.mem_iff.mp (h _ (edgeGraph_adj.mp hij).1) with hi|hj
    · subst i
      exact leaf j hij.ne
    subst j
    rw [Sym2.eq_swap]
    exact leaf i hij.ne.symm

namespace Bands.Region.Schedule
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {J : Finset (Piece n)} {V : Piece n}

def incidentStar (q : Schedule R R.children) (J : Finset (Piece n)) (V : Piece n) :=
  (q.blockEdges J).filter fun e => V ∈ Sym2.map q.U e

theorem star_acyclic (q : Schedule R R.children) (hj : J ∈ q.blocks.blocks) (hv : V ∈ J) :
    (edgeGraph (q.incidentStar J V)).IsAcyclic := by
  obtain ⟨r,rfl⟩ := q.U_onto (q.blocks.sub _ hj hv)
  apply acyclic_star r
  intro e he
  obtain ⟨a,ha,eq⟩ := Sym2.mem_map.mp (mem_filter.mp he).2
  exact q.U_inj eq ▸ ha

theorem star_total (q : Schedule R R.children) (J : Finset (Piece n)) (w : Vec q.final.card) :
    (∑ V ∈ J, ∑ e ∈ q.incidentStar J V, w e) = 2 * ∑ e ∈ q.blockEdges J, w e := by
  unfold incidentStar
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ i j =>
    obtain ⟨hf,hi,hj⟩ := q.block_mem.mp he
    have hne := (q.mem_F.mp hf).ne
    have heq : J.filter (fun V => V ∈ Sym2.map q.U s(i,j)) = {q.U i,q.U j} := by
      ext V
      rw [mem_filter,Sym2.map_mk,Sym2.mem_iff,mem_insert,mem_singleton]
      exact ⟨And.right,fun h => ⟨h.elim (fun h => h.symm ▸ hi) (fun h => h.symm ▸ hj),h⟩⟩
    rw [← sum_filter,heq,sum_insert (by simpa only [mem_singleton] using hne),
      sum_singleton,two_mul]

namespace BlockTrees
variable (B : BlockTrees q)

def capTotal (J) := ∑ e ∈ B.tree J, q.cap e

theorem capTotal_nn (hx : x ∈ subtourLP n) (J) : 0 ≤ B.capTotal J :=
  sum_nonneg fun e _ => q.cap_nn hx e

theorem inactive_empty (hj : J ∈ q.blocks.blocks) (h : ¬q.active J) :
    B.heavy J = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  have hh := B.basis J hj
  have hb := hh.sub.trans (inter_subset_right (s₁ := q.heavyEdges) (s₂ := q.blockEdges J))
  induction e using Sym2.ind with
  | _ i j =>
    obtain ⟨_,hi,hj⟩ := q.block_mem.mp (hb he)
    apply h
    rcases q.basis_touches hh (q.adj_of_mem (hb.trans (q.block_sub J)) he) with ho|ho
    · exact ⟨_,mem_inter.mpr ⟨hi,ho⟩⟩
    exact ⟨_,mem_inter.mpr ⟨hj,ho⟩⟩

theorem star_le (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks) (h : ¬q.active J)
    (hv : V ∈ J) : (∑ e ∈ q.incidentStar J V, q.cap e) ≤ B.capTotal J := by
  obtain ⟨T,hT,hs⟩ := extend ((q.block_sub J).trans q.F_sub)
    (show q.incidentStar J V ⊆ q.blockEdges J from filter_subset _ _) (q.star_acyclic hj hv)
  have hem := B.inactive_empty hj h
  have ht := (B.best J hj).best T hT (by rw [hem]; exact empty_subset _)
  rw [hem,sdiff_empty,sdiff_empty] at ht
  exact (sum_le_sum_of_subset_of_nonneg hs (fun e _ _ => q.cap_nn hx e)).trans ht

theorem cap_eq_mass (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks) (h : ¬q.active J)
    (hc : B.capTotal J < 1) {e} (he : e ∈ q.blockEdges J) :
    q.cap e = Incidence.mass x q.U e := by
  induction e using Sym2.ind with
  | _ i j =>
    have hi := (q.block_mem.mp he).2.1
    have hs : s(i,j) ∈ q.incidentStar J (q.U i) :=
      mem_filter.mpr ⟨he,Sym2.mem_map.mpr ⟨i,Sym2.mem_mk_left i j,rfl⟩⟩
    have hl := (single_le_sum (f := q.cap) (fun a _ => q.cap_nn hx a) hs).trans_lt
      ((B.star_le hx hj h hi).trans_lt hc)
    unfold cap at hl ⊢
    exact min_eq_right (le_of_not_ge fun ge => hl.ne (min_eq_left ge))

theorem mass_bound (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks) (h : ¬q.active J)
    (hc : B.capTotal J < 1) : 2*q.blockMass J ≤ J.card*B.capTotal J := by
  have he := sum_congr (s₁ := q.blockEdges J) rfl (fun _ he => B.cap_eq_mass hx hj h hc he)
  rw [blockMass,← he,← q.star_total]
  exact (sum_le_sum fun _ hv => B.star_le hx hj h hv).trans_eq (by
    rw [sum_const,nsmul_eq_mul])

/-- A refinement valid also for two-vertex blocks. -/
theorem inactive_scaled (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks) (h : ¬q.active J) :
    ((J.card:ℝ)-1) * (1-B.capTotal J) ≤ q.deficiency J := by
  have hs : (2:ℝ) ≤ J.card := by exact_mod_cast q.blocks.size_two hj
  rcases lt_or_ge (B.capTotal J) 1 with ht|ht
  · have hc := mul_nonneg (sub_nonneg.mpr hs) (B.capTotal_nn hx J)
    refine le_trans ?_ (le_max_left _ _)
    linarith only [hc,B.mass_bound hx hj h ht]
  exact (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hs]) (sub_nonpos.mpr ht)).trans
    (le_max_right _ _)

theorem inactive_half (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks) (h : ¬q.active J)
    (hs : 3 ≤ J.card) : 1 - B.capTotal J ≤ q.deficiency J / 2 := by
  have hn : 0 ≤ q.deficiency J := le_max_right _ _
  rcases le_total 1 (B.capTotal J) with ht|ht
  · linarith only [ht,hn]
  have h3 : (3:ℝ) ≤ J.card := by exact_mod_cast hs
  have hc := mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr ht)
  linarith only [B.inactive_scaled hx hj h,hc]

end BlockTrees
end Bands.Region.Schedule
end Reservations

