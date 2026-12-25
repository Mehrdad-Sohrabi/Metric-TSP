import CloudKeepScan

/-!
# The second search and its guarantee

A fixed heavy edge or large bridge enters every positive prefix. Extra
heavy edges used in the scan contribute no selected edge to that prefix.
This recovers the prescribed Kruskal search on the full unweighted graph.
-/
noncomputable section
namespace Reservations.Paper.Basis.ScanPrice
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Graphic Paths.Search Paths.Polygon.Problem Bands Region.Schedule SimpleGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8800

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {A B : q.BlockTrees} {Q : Book q.F q.U}
    {Y : Labels q.final.card} {J : Finset (Piece n)}

theorem keeps (h : Result Y A Q) (eq : B.fixed = Y ∩ q.heavyEdges) :
    B.prescribed ⊆ Y := by
  refine union_subset (by rw [eq];exact inter_subset_left) ?_
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    refine BlockTrees.bridge_mandatory h.tree.sub he ?_
    rw [h.tree.reach]
    have hf := (mem_filter.mp he).1
    exact (edgeGraph_adj.mpr ⟨hf,fun hh => (q.mem_F.mp hf).ne (congrArg q.U hh)⟩).reachable

theorem plain_score {e : Label q.final.card} (he : e ∉ q.heavyEdges) :
    (-score q Q) e = Q.rate B.prescribed paperStop e := by
  have hn : e ∉ B.fixed := fun h => he (B.fixed_supported h)
  simp only [Pi.neg_apply,score,ite_eq_right he,neg_neg,Book.rate,BlockTrees.prescribed,
    mem_union,hn,false_or]

theorem second_scan (h : Result Y A Q) (eq : B.fixed = Y ∩ q.heavyEdges) :
    SearchTree q.F (Q.rate B.prescribed paperStop) Y := by
  refine ⟨h.tree.sub,h.tree.acyclic,h.tree.reach,?_⟩
  intro t
  rcases le_or_gt t 0 with ht|ht
  · exact zero_rank fun e he =>
      ht.trans (Q.rate_range B.prescribed paperStop (rho_nn.trans paper_stop_le) he).1
  refine shrink (strict h.heavy h.finish t) ?_ ?_
  · intro e he
    by_cases hh : e ∈ q.heavyEdges
    · exact mem_union_left _ hh
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp he).1,by
      rw [plain_score (B:=B) hh];exact (mem_filter.mp he).2⟩)
  intro e he
  obtain ⟨hy,hg⟩ := mem_inter.mp he
  refine mem_filter.mpr ⟨h.tree.sub hy,?_⟩
  by_cases hh : e ∈ q.heavyEdges
  · have hB : e ∈ B.prescribed := mem_union_left _ (by rw [eq];exact mem_inter.mpr ⟨hy,hh⟩)
    rwa [Book.rate,ite_eq_left hB]
  rw [← plain_score hh]
  exact (mem_filter.mp ((mem_union.mp hg).resolve_left hh)).2

theorem price_search_given (hx : x ∈ subtourLP n) {stop : ℝ} {p : Vec q.final.card}
    {E H : Labels q.final.card} (g : Prices q.F p stop)
    (hb : E ⊆ H) (hbr : ∀ e ∈ E, (edgeGraph q.F).IsBridge e)
    (hh : H ⊆ q.F) (h0 : ∀ e ∈ H, p e = 0)
    (hT : SearchTree q.F p Y) (hsub : H ⊆ Y) :
    (∑ e ∈ Y \ H, p e) + stop*(2*q.steps.card + (∑ s ∈ q.steps, (s.increase R : ℝ))) ≤
      stop*(2*q.steps.card + q.D/2 - q.prescribedDeficit E) +
      ∑ e ∈ q.F \ H, Incidence.mass x q.U e * g.connection e := by
  have h := g.cost hx (card_pos.mpr q.final_nonempty) q.U
    (fun i => (R.mem_children.mp (q.final_sub (q.U_mem i))).1.nonempty)
    (fun i j h => R.children_disjoint (q.final_sub (q.U_mem i)) (q.final_sub (q.U_mem j))
      (fun h' => h (q.U_inj h'))) (hb.trans hh) (fun _ h => h0 _ (hb h)) hbr hT
  have hq : (∑ i, Incidence.missing x q.U q.F i) = ∑ V ∈ q.final, q.loss V := by
    simp_rw [q.missing_eq]
    exact q.reindex q.loss
  rw [hq,← q.pieces_card,q.piece_count] at h
  have free : (∑ e ∈ H, Incidence.mass x q.U e * g.connection e) = 0 := by
    refine sum_eq_zero fun e he => ?_
    rw [le_antisymm ((g.bound (hh he)).trans_eq (h0 _ he)) (g.range _).1,mul_zero]
  rw [sum_sdiff_eq_sub hsub,sum_eq_zero h0,sum_sdiff_eq_sub hh,free,D,prescribedDeficit]
  linarith only [h]

theorem guarantee (hx : x ∈ subtourLP n) (hq : q.Full) {S : q.PriceSeed}
    (P : PriceRun S B) : P.Bound := by
  have hT := P.search
  have hsub := P.contains
  have hl := P.bought
  have hb : q.deficient ⊆ B.prescribed := (filter_subset _ _).trans subset_union_right
  have hh := B.prescribed_supported.trans q.prescribed_sub
  have hcost := price_search_given hx P.layers hb (fun _ he => (mem_filter.mp
    (mem_filter.mp he).1).2.1) hh (fun _ he => ite_eq_left he) hT hsub
  have hprice :
      P.paid + R.price*(paperStop*q.attachmentCount + P.chordSaving +
        ∑ e ∈ q.heavyEdges \ B.fixed, S.book.available x e) ≤
        R.price*(B.common S.book P.tree paperStop + ∑ e ∈ B.fixed,
          S.book.correction x e (P.labels e)) := by
    apply (add_le_add (q.purchase_cost hsub hl) le_rfl).trans
    rw [← mul_add,BlockTrees.common,PriceRun.chordSaving,BlockTrees.savings,attachmentCount]
    apply mul_le_mul_of_nonneg_left _ (d.positive R.level).le
    rw [q.credit_eq] at hcost
    have hsum := B.search_refund S.book P.layers hx
    have hbr := B.extra_bridges S.book P.labels hx hq
    linarith only [hsum,hcost,hbr]
  intro W G hf
  have h := mul_le_mul_of_nonneg_left
    (W.regional_premium G S.book P.labels hx hq hf)
    (show 0 ≤ R.price from (d.positive R.level).le)
  unfold PriceRun.previous
  linarith only [hprice,h]

end Reservations.Paper.Basis.ScanPrice
#print axioms Reservations.Paper.Basis.ScanPrice.guarantee
