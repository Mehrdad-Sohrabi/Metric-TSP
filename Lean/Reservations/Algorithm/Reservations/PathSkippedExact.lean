import Reservations.PathSkipped

/-!
# Kruskal skipped exactly the cycle rank (draft line 2780)

"Among its `m - 1 + z` strings Kruskal kept a spanning tree intact and skipped exactly `z`."
`skipped_le_omitted` gave one direction. Here every string has at most one omitted edge
(`string_omitted_le_one`): if `s(a, b)` is an omitted edge of the string `A`, the heavy-forest path
from `a` to `b` passes through every vertex of `A` (they have degree two in the heavy pool), so it
contains every other edge of `A`. Hence the skipped strings correspond to the omitted edges
(`skipped_eq_omitted`), and their number is the cycle rank of the heavy pool (`skipped_eq_rank`).
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
open RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J A : Finset (Piece n)}

/-- A heavy-pool edge has distinct ends in the block. -/
theorem pool_ends {i j : Fin q.final.card} (he : s(i,j) ∈ q.heavyPool J) :
    i ≠ j ∧ q.U i ∈ J ∧ q.U j ∈ J := by
  have hij : i ≠ j := by
    rintro rfl
    exact (q.mem_F.mp (q.block_sub J (inter_subset_right he))).ne rfl
  have h := q.indexed_local inter_subset_right (q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨he,hij⟩))
  exact ⟨hij,h.1,h.2⟩

/-- A core edge at an ordinary vertex of a cyclic block is a heavy-pool edge. -/
theorem core_pool (hj : J ∈ q.cyclic) {i k : Fin q.final.card} (hi : q.U i ∈ J)
    (hk : q.U k ∈ J) (ho : q.U i ∈ q.ordinary) (hadj : (core R.graph J).Adj (q.U i) (q.U k)) :
    s(i,k) ∈ q.heavyPool J := by
  have hF : s(i,k) ∈ q.F := q.mem_F.mpr hadj.1
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨hF,i,k,rfl,ho,J,(mem_filter.mp hj).1,
    (mem_filter.mp hj).2,hi,mem_usable.mpr ⟨hk,hadj⟩⟩,mem_filter.mpr ⟨hF,?_⟩⟩
  intro l hl
  rcases Sym2.mem_iff.mp hl with rfl|rfl
  · exact hi
  · exact hk

/-- At most two heavy-pool edges meet an ordinary vertex. -/
theorem pool_at_two (hj : J ∈ q.cyclic) {i : Fin q.final.card} (ho : q.U i ∈ q.ordinary)
    {e e' e'' : Sym2 (Fin q.final.card)} (he : e ∈ q.heavyPool J) (he' : e' ∈ q.heavyPool J)
    (he'' : e'' ∈ q.heavyPool J) (hi : i ∈ e) (hi' : i ∈ e') (hi'' : i ∈ e'') (hne : e ≠ e') :
    e'' = e ∨ e'' = e' := by
  obtain ⟨j,rfl⟩ := Sym2.mem_iff_exists.mp hi
  obtain ⟨j',rfl⟩ := Sym2.mem_iff_exists.mp hi'
  obtain ⟨j'',rfl⟩ := Sym2.mem_iff_exists.mp hi''
  have nb : ∀ k, s(i,k) ∈ q.heavyPool J → q.U k ∈ usable R.graph J (q.U i) := by
    intro k hk
    obtain ⟨hik,-,hkJ⟩ := q.pool_ends hk
    exact mem_usable.mpr ⟨hkJ,(q.pool_core hj hk hik).1⟩
  have hiJ : q.U i ∈ J := (q.pool_ends he).2.1
  have h2 := q.ordinary_degree (mem_filter.mp hj).1 hiJ ho
  by_contra hcon
  push Not at hcon
  have hjj' : q.U j ≠ q.U j' := fun h => hne (by rw [q.U_inj h])
  have hj''j : q.U j'' ≠ q.U j := fun h => hcon.1 (by rw [q.U_inj h])
  have hj''j' : q.U j'' ≠ q.U j' := fun h => hcon.2 (by rw [q.U_inj h])
  have hsub : ({q.U j,q.U j',q.U j''} : Finset (Piece n)) ⊆ usable R.graph J (q.U i) := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact nb j he
    · exact nb j' he'
    · exact nb j'' he''
  have h3 : ({q.U j,q.U j',q.U j''} : Finset (Piece n)).card = 3 :=
    card_eq_three.mpr ⟨_,_,_,hjj',hj''j.symm,hj''j'.symm,rfl⟩
  have := card_le_card hsub
  omega

/-- A string has at most one omitted edge. -/
theorem string_omitted_le_one (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hA : A ∈ q.strings J) {e₁ e₂ : Sym2 (Fin q.final.card)}
    (h₁ : e₁ ∈ q.stringEdges J A \ H) (h₂ : e₂ ∈ q.stringEdges J A \ H) : e₁ = e₂ := by
  obtain ⟨h₁A,h₁H⟩ := mem_sdiff.mp h₁
  obtain ⟨h₂A,h₂H⟩ := mem_sdiff.mp h₂
  obtain ⟨hp₁,a,ha,hUa⟩ := mem_filter.mp h₁A
  obtain ⟨hp₂,c,hc,hUc⟩ := mem_filter.mp h₂A
  obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp ha
  obtain ⟨d,rfl⟩ := Sym2.mem_iff_exists.mp hc
  obtain ⟨hab,-,-⟩ := q.pool_ends hp₁
  have hJf : J ⊆ q.final := q.blocks.sub _ (mem_filter.mp hj).1
  have hAo : A ⊆ J ∩ q.ordinary := component_sub hA
  -- a heavy-forest path from `a` to `b`
  have hr : (edgeGraph H).Reachable a b := by
    rw [hh.reach]
    exact (edgeGraph_adj.mpr ⟨hp₁,hab⟩).reachable
  obtain ⟨W,hWp⟩ := hr.some.toPath
  have hWH : ∀ e ∈ W.edges, e ∈ H := by
    intro e he
    have h := W.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ u v => exact (edgeGraph_adj.mp h).1
  have hnil : ¬ W.Nil := Walk.not_nil_of_ne hab
  -- at a vertex of the string on the path, every pool edge other than `s(a,b)` is on the path
  have key : ∀ v : Fin q.final.card, q.U v ∈ A → v ∈ W.support →
      ∀ e ∈ q.heavyPool J, v ∈ e → e ≠ s(a,b) → e ∈ W.edges := by
    intro v hvA hvW e he hve hne
    have hvo : q.U v ∈ q.ordinary := (mem_inter.mp (hAo hvA)).2
    by_cases hva : v = a
    · rw [hva] at hve hvo
      have hf := Walk.mk_start_snd_mem_edges hnil
      have hfH := hWH _ hf
      have hfne : s(a,W.snd) ≠ s(a,b) := fun h => h₁H (h ▸ hfH)
      rcases q.pool_at_two hj hvo (hh.sub hfH) hp₁ he (Sym2.mem_mk_left _ _)
        (Sym2.mem_mk_left _ _) hve hfne with h|h
      · rw [h]; exact hf
      · exact absurd h hne
    by_cases hvb : v = b
    · rw [hvb] at hve hvo
      have hl := Walk.mk_penultimate_end_mem_edges hnil
      have hlH := hWH _ hl
      have hlne : s(W.penultimate,b) ≠ s(a,b) := fun h => h₁H (h ▸ hlH)
      rcases q.pool_at_two hj hvo (hh.sub hlH) hp₁ he (Sym2.mem_mk_right _ _)
        (Sym2.mem_mk_right _ _) hve hlne with h|h
      · rw [h]; exact hl
      · exact absurd h hne
    -- an interior vertex of the path: split the path there
    have hn₁ : ¬ (W.takeUntil v hvW).Nil := Walk.not_nil_of_ne (Ne.symm hva)
    have hn₂ : ¬ (W.dropUntil v hvW).Nil := Walk.not_nil_of_ne hvb
    have hl := Walk.mk_penultimate_end_mem_edges hn₁
    have hf := Walk.mk_start_snd_mem_edges hn₂
    have hedges : W.edges = (W.takeUntil v hvW).edges ++ (W.dropUntil v hvW).edges := by
      conv_lhs => rw [← W.take_spec hvW]
      exact Walk.edges_append _ _
    have hl' : s((W.takeUntil v hvW).penultimate,v) ∈ W.edges := by
      rw [hedges]; exact List.mem_append_left _ hl
    have hf' : s(v,(W.dropUntil v hvW).snd) ∈ W.edges := by
      rw [hedges]; exact List.mem_append_right _ hf
    have hdist : s((W.takeUntil v hvW).penultimate,v) ≠ s(v,(W.dropUntil v hvW).snd) := by
      intro h
      have hnd := hWp.edges_nodup
      rw [hedges] at hnd
      exact List.disjoint_of_nodup_append hnd hl (h ▸ hf)
    rcases q.pool_at_two hj hvo (hh.sub (hWH _ hl')) (hh.sub (hWH _ hf')) he
      (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) hve hdist with h|h
    · rw [h]; exact hl'
    · rw [h]; exact hf'
  -- every vertex of the string lies on the path
  have hall : ∀ y ∈ A, ∃ k, q.U k = y ∧ k ∈ W.support := by
    intro y hy
    have hreach : (remaining (core R.graph J) (J ∩ q.ordinary)).Reachable (q.U a) y := by
      rw [component_eq hA hUa] at hy
      exact (mem_cluster.mp hy).2
    refine propagate_reachable hreach (fun y => y ∈ A → ∃ k, q.U k = y ∧ k ∈ W.support)
      (fun _ => ⟨a,rfl,W.start_mem_support⟩) ?_ hy
    intro y₁ y₂ h₁ hadj hy₂
    obtain ⟨hcore,hy₁J,hy₂J⟩ := hadj
    have hy₁A : y₁ ∈ A := component_adj hA hy₂ hy₁J hcore.symm
    obtain ⟨i,rfl,hiW⟩ := h₁ hy₁A
    obtain ⟨k,rfl⟩ := q.U_onto (hJf (mem_inter.mp hy₂J).1)
    have hpool := q.core_pool hj (mem_inter.mp hy₁J).1 (mem_inter.mp hy₂J).1
      (mem_inter.mp hy₁J).2 hcore
    refine ⟨k,rfl,?_⟩
    by_cases hik : s(i,k) = s(a,b)
    · rcases Sym2.eq_iff.mp hik with ⟨-,rfl⟩|⟨-,rfl⟩
      · exact W.end_mem_support
      · exact W.start_mem_support
    · exact W.snd_mem_support_of_mem_edges (key i hy₁A hiW _ hpool (Sym2.mem_mk_left _ _) hik)
  -- the second omitted edge is on the path, hence in the forest
  by_contra hne
  obtain ⟨k,hk,hkW⟩ := hall _ hUc
  rw [q.U_inj hk] at hkW
  exact h₂H (hWH _ (key c hUc hkW _ hp₂ (Sym2.mem_mk_left _ _) (fun h => hne h.symm)))

/-- The omitted edges are the edges of the skipped strings outside the forest. -/
theorem omitted_cover (hj : J ∈ q.cyclic) :
    q.poolOmitted H J ⊆ (q.skippedStrings H J).biUnion (fun A => q.stringEdges J A \ H) := by
  intro e he
  obtain ⟨hp,hnH⟩ := mem_sdiff.mp he
  induction e using Sym2.ind with
  | _ i j =>
    obtain ⟨hij,hiJ,hjJ⟩ := q.pool_ends hp
    have hend : ∃ l ∈ s(i,j), q.U l ∈ J ∩ q.ordinary := by
      rcases (q.pool_core hj hp hij).2 with ho|ho
      · exact ⟨i,Sym2.mem_mk_left _ _,mem_inter.mpr ⟨hiJ,ho⟩⟩
      · exact ⟨j,Sym2.mem_mk_right _ _,mem_inter.mpr ⟨hjJ,ho⟩⟩
    obtain ⟨l,hl,hlo⟩ := hend
    have hstr : cluster (core R.graph J) (J ∩ q.ordinary) (q.U l) ∈ q.strings J :=
      mem_image_of_mem _ hlo
    have hmem : s(i,j) ∈ q.stringEdges J (cluster (core R.graph J) (J ∩ q.ordinary) (q.U l)) :=
      mem_filter.mpr ⟨hp,l,hl,cluster_self _ hlo⟩
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hstr,fun hsub => hnH (hsub hmem)⟩,
      mem_sdiff.mpr ⟨hmem,hnH⟩⟩

/-- Kruskal skipped exactly as many strings as there are omitted edges. -/
theorem skipped_eq_omitted (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) :
    (q.skippedStrings H J).card = (q.poolOmitted H J).card := by
  refine le_antisymm (q.skipped_le_omitted hj) ?_
  have h1 := card_le_card (q.omitted_cover (H := H) hj)
  have h2 := card_biUnion_le (s := q.skippedStrings H J) (t := fun A => q.stringEdges J A \ H)
  have h3 : ∑ A ∈ q.skippedStrings H J, (q.stringEdges J A \ H).card ≤
      ∑ _A ∈ q.skippedStrings H J, 1 := by
    refine sum_le_sum fun A hA => card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
    exact q.string_omitted_le_one hj hh (mem_filter.mp hA).1 h₁ h₂
  rw [sum_const,smul_eq_mul,mul_one] at h3
  omega

/-- The skipped strings number the cycle rank of the heavy pool: in each surviving component with
`m` terminals and cycle rank `z`, Kruskal skipped exactly `z` strings. -/
theorem skipped_eq_rank (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) :
    ((q.skippedStrings H J).card:ℝ) =
      (q.heavyPool J).card - q.final.card + numComp (q.heavyPool J) := by
  rw [q.skipped_eq_omitted hj hh]
  exact q.poolOmitted_count hh

end Reservations.Bands.Region.Schedule
