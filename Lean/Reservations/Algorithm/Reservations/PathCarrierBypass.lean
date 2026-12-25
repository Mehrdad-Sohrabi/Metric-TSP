import Reservations.PathCarrierForest

/-!
# Section 6.3, an actual bypass with its recovered incidence

The new edge connects the two components after deleting the witness,
so adjoining it to any retained subset of the unmarked edges preserves
acyclicity. Its interval price pays the exact 1−θ−ρ edit credit.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search
set_option maxHeartbeats 3400000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J : Finset (Piece n)} {H : Labels q.final.card}
  {U p t : Piece n} {l : Label q.final.card → Label n}

structure Jump (q : Schedule R R.children) (H : Labels q.final.card) (J : Finset (Piece n))
    (U : Piece n) extends q.Bypass H J U where
  idx : Label q.final.card
  block : idx ∈ q.blockEdges J
  used : link ∈ labels q.U idx
  across : ¬ Paths.Search.joined (q.restEdges H U) idx

theorem rest_smaller (U) :
    Exposure.remaining (q.indexed (q.restEdges H U)) J ≤
      Exposure.remaining (q.indexed H) (J.erase U) := by
  intro A B h
  obtain ⟨he,ha,hb⟩ := h
  have hm := q.indexed_mono (show q.restEdges H U ⊆ H from filter_subset _ _) he
  refine ⟨hm,?_⟩
  obtain ⟨i,j,rfl,rfl,hij⟩ := he
  have hn := (q.rest_mem.mp (edgeGraph_adj.mp hij).1).2
  rw [Sym2.map_mk,Sym2.mem_iff,not_or] at hn
  exact ⟨mem_erase.mpr ⟨Ne.symm hn.1,ha⟩,mem_erase.mpr ⟨Ne.symm hn.2,hb⟩⟩

theorem jump_exists (hj : J ∈ q.cyclic) (tree : q.OnTree H J l)
    (a : Interior R.graph (q.indexed H) J U p t) : Nonempty (q.Jump H J U) := by
  obtain ⟨V,hv,W,hw,he,hvp,hwt⟩ := q.bypass_exists hj tree a
  obtain ⟨i,rfl⟩ := q.U_onto (q.blocks.sub _ tree.member (mem_erase.mp hv).2)
  obtain ⟨j,rfl⟩ := q.U_onto (q.blocks.sub _ tree.member (mem_erase.mp hw).2)
  obtain ⟨b,hb⟩ := he.2
  obtain ⟨hb,hm⟩ := mem_inter.mp hb
  refine ⟨⟨⟨b,⟨_,hv,_,hw,he.ne,hb⟩,?_,?_⟩,s(i,j),
    q.block_mem.mpr ⟨q.mem_F.mpr he,(mem_erase.mp hv).2,(mem_erase.mp hw).2⟩,hb,?_⟩⟩
  · have hcost : c b < d.s (R.level+1) := (mem_filter.mp hm).2
    rw [d.succ,Bands.factor] at hcost
    exact hcost.le
  · intro A l hL hh h0 h1
    have connect := fun {X Y} hr => q.rest_agree hL hh h0 (V := X) (W := Y) hr
    have h := (hh _ (mem_erase.mp hv).2).equal (hh _ (mem_erase.mp hw).2) hb h1
    have both := (connect hvp).trans (h.trans (connect hwt).symm)
    have same (v : Piece n) (h' : v ∈ J.erase U) : See A p = See A v :=
      (a.either tree.connect h').elim (fun h => connect h) (fun h => both.trans (connect h))
    exact fun v hv w hw => (same _ hv).symm.trans (same _ hw)
  intro hr
  have h' := q.block_reach ((filter_subset _ _).trans tree.forest.sub)
    (show (edgeGraph (q.restEdges H U)).Reachable i j from hr)
  exact a.separated (hvp.trans ((h'.mono (q.rest_smaller U)).trans hwt.symm))

namespace Jump
variable {q} (z : q.Jump H J U)

theorem fresh (hs : H ⊆ q.F) : z.idx ∉ q.restEdges H U := by
  intro he
  exact z.across (mem_filter.mp (subset_induced q.F_sub
    ((filter_subset _ _).trans hs) he)).2

theorem acyclic {F : Labels q.final.card} (hs : F ⊆ q.restEdges H U)
    (hh : (edgeGraph H).IsAcyclic) : (edgeGraph (insert z.idx F)).IsAcyclic := by
  have ha := isAcyclic_of_subset (hs.trans (filter_subset _ _)) hh
  have hn := z.across
  generalize z.idx = e at hn ⊢
  induction e using Sym2.ind with
  | _ i j =>
    have hm : ¬ (edgeGraph F).Reachable i j :=
      fun h => hn (h.mono (edgeGraph_mono hs))
    refine IsAcyclic.anti ?_ (ha.sup_edge_of_not_reachable hm)
    intro u v h
    obtain ⟨he,hne⟩ := edgeGraph_adj.mp h
    rw [sup_adj,edge_adj]
    rcases mem_insert.mp he with he|he
    · exact Or.inr ⟨Sym2.eq_iff.mp he,hne⟩
    exact Or.inl (edgeGraph_adj.mpr ⟨he,hne⟩)

theorem credit (tree : q.OnTree H J l) (ho : U ∈ q.ordinary)
    {p t} (ne : p ≠ t) {a b : Label q.final.card} (ha : a ∈ H) (hb : b ∈ H)
    (ea : Sym2.map q.U a = s(U,p)) (eb : Sym2.map q.U b = s(U,t)) :
    Charge c c x (z.toBypass.kit l a) + R.price*(1-(Column.theta:ℝ)-Column.rho) ≤
      ∑ e ∈ H, c (l e) := by
  have hu : U ∈ q.final := q.ordinary_final ho
  have hc : q.loss U ≤ (Column.theta:ℝ) := (mem_filter.mp ho).2.1
  have hs : 0 ≤ R.price := (d.positive R.level).le
  have ff : Rule.fee c x (Bypass.rule q U (l a)) = c (l a)*q.loss U :=
    congrArg (c (l a) * ·) (q.all_fee hu)
  have fee := mul_le_mul_of_nonneg_left hc (hs.trans (tree.valid ha))
  have save := mul_le_mul_of_nonneg_right (tree.valid ha)
    (show 0 ≤ 1-(Column.theta:ℝ) by norm_num [Column.theta])
  have price := z.price
  rw [Grid.mu_eq] at price
  rw [Bypass.kit,Route.charge_eq,cost_add,cost_copies,
    show cost c {z.link} = c z.link from by simp [cost],
    Multiset.map_singleton,Multiset.sum_singleton,ff]
  linarith only [q.bypass_sum tree (fun _ => le_rfl) ne ha hb ea eb,price,fee,save,tree.valid hb]

end Jump
end Reservations.Bands.Region.Schedule
