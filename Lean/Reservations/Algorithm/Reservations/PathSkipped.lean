import Reservations.PathMainStops

/-!
# Kruskal-skipped strings, `X_F` and `X_P` (start of §path:cycles, draft line 2779)

The draft: "Consider a surviving component with `m` terminals and cycle rank `z`. Among its
`m - 1 + z` strings Kruskal kept a spanning tree intact and skipped exactly `z`. Thus we need
`2fz`". Bridge strings are intact (line 2488). The exchanges (`X_F`) and premiums (`X_P`) of a
skipped surviving string `B` are `X_B` and `T X_B`, where `X_s` is the sum of `ℓ_i` over the
distinct ordinary ends of `s` and `M_s` their maximum.

The heavy pool `q.heavyPool J` consists of the string edges (core edges with an ordinary end), and
the heavy forest `H` is a spanning forest of it. Modelled here:

* `stringEdges J A`: the pool edges with an end in the string `A` (its interior and terminal
  edges); `StringIntact`, `skippedStrings`; `poolOmitted`: the pool edges outside `H`.
* `poolOmitted_count`: `|pool \ H| = |pool| - |V| + c(pool)`, the cycle rank of the heavy pool.
* `stringEdges_disjoint`, `skipped_le_omitted`: distinct strings have disjoint edges, so there
  are at most as many skipped strings as the cycle rank: the cost `2f` per skipped string is at
  most `2f` times the cycle rank (`skip_cost_le`).
* `omitted_survives`, `skipped_survives`: the ordinary end of an omitted edge lies on a surviving
  string (`Survives`), so every skipped string survives and bridge strings are intact.
* `stringOrdEnds`, `stringEndSum` (`X_s`), `stringEndMax` (`M_s`), with `M_s ≤ X_s ≤ 2M_s`;
  `skipExchange` (`Σ X_B` over skipped strings, the exchange part of `X_F`) and `skipPremium`
  (`T Σ X_B`, the `X_P` part).
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
open RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H T : Labels q.final.card} {J A B : Finset (Piece n)}

/-- A heavy-pool edge is a core edge with an ordinary end. -/
theorem pool_core (hj : J ∈ q.cyclic) {i j : Fin q.final.card} (he : s(i,j) ∈ q.heavyPool J)
    (hne : i ≠ j) :
    (core R.graph J).Adj (q.U i) (q.U j) ∧ (q.U i ∈ q.ordinary ∨ q.U j ∈ q.ordinary) := by
  have hadj : (q.indexed (q.heavyPool J)).Adj (q.U i) (q.U j) :=
    q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨he,hne⟩)
  obtain ⟨hu,hv⟩ := q.indexed_local inter_subset_right hadj
  have h := (mem_inter.mp he).1
  obtain ⟨_,u,v,h',ho,K,hK,hb,hu',hv'⟩ := mem_filter.mp h
  have hc := (mem_filter.mp ho).1
  have hk : K ∈ q.cyclic := mem_filter.mpr ⟨hK,hb⟩
  rcases Sym2.eq_iff.mp h' with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · subst u v
    rw [← q.only_block (mem_filter.mp hj).1 hk hu hu' hc] at hv'
    exact ⟨(mem_usable.mp hv').2,.inl ho⟩
  · subst u v
    rw [← q.only_block (mem_filter.mp hj).1 hk hv hu' hc] at hv'
    have hcj : (core R.graph J).Adj (q.U j) (q.U i) := (mem_usable.mp hv').2
    exact ⟨hcj.symm,.inr ho⟩

/-- The edges of the string `A`: heavy-pool edges with an end in `A`. -/
def stringEdges (J A : Finset (Piece n)) : Labels q.final.card :=
  (q.heavyPool J).filter fun e => ∃ i ∈ e, q.U i ∈ A

/-- A string is intact if the heavy forest keeps all its edges. -/
def StringIntact (H : Labels q.final.card) (J A : Finset (Piece n)) : Prop :=
  q.stringEdges J A ⊆ H

/-- The strings skipped by the heavy forest (Kruskal). -/
def skippedStrings (H : Labels q.final.card) (J : Finset (Piece n)) : Finset (Finset (Piece n)) :=
  (q.strings J).filter fun A => ¬ q.StringIntact H J A

/-- The heavy-pool edges outside the heavy forest. -/
def poolOmitted (H : Labels q.final.card) (J : Finset (Piece n)) : Labels q.final.card :=
  q.heavyPool J \ H

/-- The string through an ordinary vertex lies on a cycle of strings. -/
def StringSurvives (J A : Finset (Piece n)) : Prop := ∃ u ∈ A, q.Survives J u

/-- The omitted pool edges number the cycle rank of the heavy pool. -/
theorem poolOmitted_count (hh : Forest H (q.heavyPool J)) :
    ((q.poolOmitted H J).card:ℝ) =
      (q.heavyPool J).card - q.final.card + numComp (q.heavyPool J) := by
  have h := hh.count (inter_subset_right.trans ((q.block_sub J).trans q.F_sub))
  have hc : ((q.poolOmitted H J).card:ℝ) + H.card = (q.heavyPool J).card := by
    exact_mod_cast card_sdiff_add_card_eq_card hh.sub
  linarith

/-- Distinct strings have disjoint edges. -/
theorem stringEdges_disjoint (hj : J ∈ q.cyclic) (hA : A ∈ q.strings J) (hB : B ∈ q.strings J)
    (hne : A ≠ B) : Disjoint (q.stringEdges J A) (q.stringEdges J B) := by
  refine disjoint_left.mpr fun e heA heB => hne ?_
  obtain ⟨hp,a,ha,hUa⟩ := mem_filter.mp heA
  obtain ⟨-,b,hb,hUb⟩ := mem_filter.mp heB
  by_cases hab : a = b
  · subst hab
    rw [component_eq hA hUa,component_eq hB hUb]
  · have he : e = s(a,b) := (Sym2.mem_and_mem_iff hab).mp ⟨ha,hb⟩
    subst he
    have hadj := (q.pool_core hj hp hab).1
    have hbJ : q.U b ∈ J ∩ q.ordinary := component_sub hB hUb
    have hbA := component_adj hA hUa hbJ hadj
    rw [component_eq hA hbA,component_eq hB hUb]

/-- There are at most as many skipped strings as omitted pool edges. -/
theorem skipped_le_omitted (hj : J ∈ q.cyclic) :
    (q.skippedStrings H J).card ≤ (q.poolOmitted H J).card := by
  have hsub : (q.skippedStrings H J).biUnion (fun A => q.stringEdges J A \ H) ⊆
      q.poolOmitted H J := by
    intro e he
    obtain ⟨A,-,he⟩ := mem_biUnion.mp he
    obtain ⟨he,hnH⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨(mem_filter.mp he).1,hnH⟩
  have hdisj : ((q.skippedStrings H J : Finset (Finset (Piece n))) :
      Set (Finset (Piece n))).PairwiseDisjoint (fun A => q.stringEdges J A \ H) := by
    intro A hA B hB hne
    exact (q.stringEdges_disjoint hj (mem_filter.mp (mem_coe.mp hA)).1
      (mem_filter.mp (mem_coe.mp hB)).1 hne).mono sdiff_subset sdiff_subset
  have hcard := card_biUnion hdisj
  have hge : ∀ A ∈ q.skippedStrings H J, 1 ≤ (q.stringEdges J A \ H).card := by
    intro A hA
    obtain ⟨e,he⟩ := not_subset.mp (mem_filter.mp hA).2
    exact card_pos.mpr ⟨e,mem_sdiff.mpr he⟩
  have h1 : (q.skippedStrings H J).card ≤ ∑ A ∈ q.skippedStrings H J, (q.stringEdges J A \ H).card := by
    rw [card_eq_sum_ones]
    exact sum_le_sum hge
  have h2 := card_le_card hsub
  omega

/-- The cost `2f` per skipped string is at most `2f` times the cycle rank of the heavy pool. -/
theorem skip_cost_le (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) :
    2*(Column.f:ℝ)*(q.skippedStrings H J).card ≤
      2*(Column.f:ℝ)*((q.heavyPool J).card - q.final.card + numComp (q.heavyPool J)) := by
  have h := q.skipped_le_omitted (H := H) hj
  have hR : ((q.skippedStrings H J).card:ℝ) ≤ (q.poolOmitted H J).card := by exact_mod_cast h
  rw [← q.poolOmitted_count hh]
  have hf : (0:ℝ) ≤ 2*(Column.f:ℝ) := by norm_num [Column.f]
  exact mul_le_mul_of_nonneg_left hR hf

/-- A path leaves its start along a first edge and never returns. -/
theorem path_first {V : Type*} {G : SimpleGraph V} {a b : V} (w : G.Walk a b) (hw : w.IsPath)
    (hab : a ≠ b) : ∃ c, G.Adj a c ∧ ∃ w' : G.Walk c b, a ∉ w'.support := by
  cases w with
  | nil => exact absurd rfl hab
  | cons h w' => exact ⟨_,h,w',((Walk.cons_isPath_iff h w').mp hw).2⟩

/-- The ordinary end of an omitted pool edge lies on a surviving string: its two core neighbours
stay joined by heavy-forest edges after deleting it. -/
theorem omitted_survives (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    {i j : Fin q.final.card} (he : s(i,j) ∈ q.poolOmitted H J) (ho : q.U i ∈ q.ordinary) :
    q.Survives J (q.U i) := by
  obtain ⟨hp,hnH⟩ := mem_sdiff.mp he
  have hij : i ≠ j := by
    rintro rfl
    exact (q.mem_F.mp (q.block_sub J (inter_subset_right hp))).ne rfl
  have hiJ : q.U i ∈ J := (q.indexed_local inter_subset_right
    (q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨hp,hij⟩))).1
  -- the H-path from `i` to `j`
  have hr : (edgeGraph H).Reachable i j := by
    rw [hh.reach]
    exact (edgeGraph_adj.mpr ⟨hp,hij⟩).reachable
  obtain ⟨k,hik,w',hw'⟩ := path_first hr.some.toPath.1 hr.some.toPath.2 hij
  -- each forest edge avoiding `i` is a string edge of `J` avoiding `U i`
  have step : ∀ a b : Fin q.final.card, (edgeGraph H).Adj a b → a ≠ i → b ≠ i →
      (remaining (q.stringGraph J) (J.erase (q.U i))).Adj (q.U a) (q.U b) := by
    intro a b hab hai hbi
    obtain ⟨habH,habn⟩ := edgeGraph_adj.mp hab
    have hc := q.pool_core hj (hh.sub habH) habn
    obtain ⟨haJ,hbJ⟩ := q.indexed_local (hh.sub.trans inter_subset_right)
      (q.indexed_adj.mpr hab)
    exact ⟨⟨hc.1,hc.2⟩,mem_erase.mpr ⟨fun h => hai (q.U_inj h),haJ⟩,
      mem_erase.mpr ⟨fun h => hbi (q.U_inj h),hbJ⟩⟩
  have key : ∀ {a b : Fin q.final.card} (w : (edgeGraph H).Walk a b), i ∉ w.support →
      (remaining (q.stringGraph J) (J.erase (q.U i))).Reachable (q.U a) (q.U b) := by
    intro a b w
    induction w with
    | nil => intro _; exact Reachable.refl _
    | @cons a c b hadj w ih =>
      intro hs
      rw [Walk.support_cons,List.mem_cons,not_or] at hs
      have hci : c ≠ i := fun h => hs.2 (h ▸ w.start_mem_support)
      have hai : a ≠ i := fun h => hs.1 h.symm
      exact (step a c hadj hai hci).reachable.trans (ih hs.2)
  have hkj := key w' hw'
  -- the core neighbours of `U i` are `U j` and `U k`
  have hkn : k ≠ j := by
    rintro rfl
    exact hnH (edgeGraph_adj.mp hik).1
  have hjN : q.U j ∈ J.filter ((core R.graph J).Adj (q.U i)) := by
    have hc := q.pool_core hj hp hij
    exact mem_filter.mpr ⟨(q.indexed_local inter_subset_right
      (q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨hp,hij⟩))).2,hc.1⟩
  have hkN : q.U k ∈ J.filter ((core R.graph J).Adj (q.U i)) := by
    obtain ⟨hikH,hikn⟩ := edgeGraph_adj.mp hik
    have hc := q.pool_core hj (hh.sub hikH) hikn
    exact mem_filter.mpr ⟨(q.indexed_local (hh.sub.trans inter_subset_right)
      (q.indexed_adj.mpr hik)).2,hc.1⟩
  have hdeg : (J.filter ((core R.graph J).Adj (q.U i))).card = 2 := by
    rw [core_neighbors]
    exact q.ordinary_degree (mem_filter.mp hj).1 hiJ ho
  have hpair : J.filter ((core R.graph J).Adj (q.U i)) = {q.U j,q.U k} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact hjN
      · rw [mem_singleton.mp hv]; exact hkN
    · rw [hdeg,card_pair (fun h => hkn (q.U_inj h).symm)]
  intro a ha b hb
  rw [hpair] at ha hb
  rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
  · exact Reachable.refl _
  · rw [mem_singleton.mp hb]; exact hkj.symm
  · rw [mem_singleton.mp ha]; exact hkj
  · rw [mem_singleton.mp ha,mem_singleton.mp hb]

/-- Every skipped string survives: bridge strings are intact (draft line 2488). -/
theorem skipped_survives (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hA : A ∈ q.skippedStrings H J) : q.StringSurvives J A := by
  obtain ⟨hAs,hnot⟩ := mem_filter.mp hA
  obtain ⟨e,heA,heH⟩ := not_subset.mp hnot
  obtain ⟨hp,a,ha,hUa⟩ := mem_filter.mp heA
  have hao : q.U a ∈ q.ordinary := (mem_inter.mp (component_sub hAs hUa)).2
  obtain ⟨b,rfl⟩ : ∃ b, e = s(a,b) := by
    induction e using Sym2.ind with
    | _ u v =>
      rcases Sym2.mem_iff.mp ha with rfl|rfl
      · exact ⟨v,rfl⟩
      · exact ⟨u,Sym2.eq_swap⟩
  exact ⟨q.U a,hUa,q.omitted_survives hj hh (mem_sdiff.mpr ⟨hp,heH⟩) hao⟩

/-- The ordinary ends of a string: its first and last ordinary vertices. -/
def stringOrdEnds (J A : Finset (Piece n)) : Finset (Piece n) := (q.ends J A).image Prod.fst

/-- `X_s`: the sum of `ℓ_i` over the distinct ordinary ends of `s`. -/
def stringEndSum (J A : Finset (Piece n)) : ℝ := ∑ i ∈ q.stringOrdEnds J A, q.loss i

/-- `M_s`: the maximum of `ℓ_i` over the ordinary ends of `s`. -/
def stringEndMax (J A : Finset (Piece n)) : ℝ := (q.stringOrdEnds J A).fold max 0 q.loss

theorem stringOrdEnds_card (hj : J ∈ q.cyclic) (ht : 2 ≤ (q.terminals J).card)
    (hA : A ∈ q.strings J) : (q.stringOrdEnds J A).card ≤ 2 := by
  obtain ⟨p,r,-,he⟩ := q.string_ends hj ht hA
  unfold stringOrdEnds
  rw [he]
  exact card_image_le.trans (card_insert_le _ _)

theorem stringOrdEnds_sub (hA : A ∈ q.strings J) : q.stringOrdEnds J A ⊆ J := by
  intro i hi
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  exact (mem_inter.mp (component_sub hA (directed_mem.mp hp).1)).1

/-- `M_s ≤ X_s ≤ 2 M_s`. -/
theorem stringEndMax_le (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (ht : 2 ≤ (q.terminals J).card) (hA : A ∈ q.strings J) :
    q.stringEndMax J A ≤ q.stringEndSum J A ∧ q.stringEndSum J A ≤ 2*q.stringEndMax J A := by
  have hJf : J ⊆ q.final := q.blocks.sub _ (mem_filter.mp hj).1
  have hnn : ∀ i ∈ q.stringOrdEnds J A, 0 ≤ q.loss i :=
    fun i hi => q.loss_nn hx (hJf (q.stringOrdEnds_sub hA hi))
  have hmax : ∀ i ∈ q.stringOrdEnds J A, q.loss i ≤ q.stringEndMax J A := by
    intro i hi
    unfold stringEndMax
    exact (le_fold_max _).mpr (.inr ⟨i,hi,le_rfl⟩)
  have hmax0 : 0 ≤ q.stringEndMax J A := by
    unfold stringEndMax
    exact (le_fold_max _).mpr (.inl le_rfl)
  constructor
  · by_cases hne : (q.stringOrdEnds J A).Nonempty
    · obtain ⟨i,hi,hmi⟩ := exists_max_image (q.stringOrdEnds J A) q.loss hne
      have hfold : q.stringEndMax J A ≤ q.loss i := by
        unfold stringEndMax
        exact (fold_max_le _).mpr ⟨hnn i hi,fun j hj => hmi j hj⟩
      exact hfold.trans (single_le_sum hnn hi)
    · unfold stringEndMax stringEndSum
      rw [not_nonempty_iff_eq_empty.mp hne,fold_empty,sum_empty]
  · unfold stringEndSum
    have h2 := q.stringOrdEnds_card hj ht hA
    calc ∑ i ∈ q.stringOrdEnds J A, q.loss i
        ≤ ∑ _i ∈ q.stringOrdEnds J A, q.stringEndMax J A := sum_le_sum hmax
      _ = (q.stringOrdEnds J A).card * q.stringEndMax J A := by rw [sum_const,nsmul_eq_mul]
      _ ≤ 2*q.stringEndMax J A := by
        have : ((q.stringOrdEnds J A).card:ℝ) ≤ 2 := by exact_mod_cast h2
        nlinarith

/-- The exchange part of `X_F` over the skipped strings: `Σ_B X_B` (draft "Exchanges"). -/
def skipExchange (H : Labels q.final.card) (J : Finset (Piece n)) : ℝ :=
  ∑ B ∈ q.skippedStrings H J, q.stringEndSum J B

/-- The premium part of `X_P` over the skipped strings: `T Σ_B X_B`. -/
def skipPremium (H : Labels q.final.card) (J : Finset (Piece n)) : ℝ :=
  (Paths.Price.T:ℝ)*q.skipExchange H J

theorem skipExchange_nn (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) :
    0 ≤ q.skipExchange H J := by
  have hJf : J ⊆ q.final := q.blocks.sub _ (mem_filter.mp hj).1
  refine sum_nonneg fun B hB => sum_nonneg fun i hi => q.loss_nn hx (hJf ?_)
  exact q.stringOrdEnds_sub (mem_filter.mp hB).1 hi

end Reservations.Bands.Region.Schedule
