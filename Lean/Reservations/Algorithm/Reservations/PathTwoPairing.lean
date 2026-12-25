import Reservations.PathTwoSeparated

/-!
# A funded pairing on every two-terminal complex block

Every failure of the test condition in such a block is incident to a
terminal with at least two retained edges. Use a skipped edge at the
other terminal. Its fundamental cycle takes at most two charges there.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J : Finset (Piece n)} {H T : Labels q.final.card}
  {e p : Label q.final.card}

theorem full_in_two (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (h : Forest H (q.heavyPool J)) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T) :
    T = H := by
  have hh := q.completion_rank hj.1 hj.2.1 h t keeps
  exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))) keeps

theorem two_failure (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (h : Forest H (q.heavyPool J)) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T)
    (he : e ∈ H \ q.trialEdges T J) :
    ∃ u ∈ e, q.U u ∈ q.terminals J ∧
      ∃ p ∈ q.heavyPool J \ H, u ∉ p ∧ ¬Paths.Search.joined (H.erase e) p := by
  obtain rfl := q.full_in_two hj ht h t keeps
  obtain ⟨U,hu,hf⟩ := mem_biUnion.mp (q.missed_flags hj.1 h t Subset.rfl he)
  rw [flags] at hf
  split at hf
  next hh =>
    have ho := hh.2.resolve_right (lt_irrefl _)
    obtain ⟨i,rfl⟩ := q.U_onto (q.blocks.sub _ (mem_filter.mp hj.1).1 hu)
    have hi : q.U i ∈ q.terminals J := mem_sdiff.mpr ⟨hu,ho⟩
    obtain ⟨hm,hi'⟩ := mem_filter.mp hf
    induction e using Sym2.ind with
    | _ a b =>
      change q.U i ∈ s(q.U a,q.U b) at hi'
      rcases Sym2.mem_iff.mp hi' with he|he
      · obtain rfl := q.U_inj he
        exact ⟨_,Sym2.mem_iff.mpr (.inl rfl),hi,q.opposite_end hj.1 ht h hi hm hh.1⟩
      obtain rfl := q.U_inj he
      rw [Sym2.eq_swap] at hm ⊢
      exact ⟨_,Sym2.mem_iff.mpr (.inl rfl),hi,q.opposite_end hj.1 ht h hi hm hh.1⟩
  exact (notMem_empty _ hf).elim

theorem omitted_terminal (hj : q.relevant J) (h : q.First H J)
    (hp : p ∈ q.heavyPool J \ H) : ∃ u ∈ p, q.U u ∈ q.terminals J := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
  by_contra! ha
  apply hn
  refine q.no_internal_cycle hj h (mem_filter.mpr ⟨hm,fun i hi => ?_⟩)
  exact by_contra fun ho => ha i hi (mem_sdiff.mpr
    ⟨(mem_filter.mp (mem_inter.mp hm).2).2 i hi,ho⟩)

theorem two_pairing (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T)
    (A : q.HeavyDirections J H T) (hs : A.Saturated) :
    Nonempty (A.Pairing A.untested) := by
  let F := A.groupLinks A.untested
  have hf : F ⊆ H \ q.trialEdges T J := fun e he =>
    mem_sdiff.mpr ⟨(mem_filter.mp he).1,fun hc => (mem_sdiff.mp
      (mem_inter.mp (mem_filter.mp he).2).1).2 (hs e (mem_filter.mp he).1 hc)⟩
  letI : Nonempty (Fin q.final.card) := ⟨⟨0,card_pos.mpr q.final_nonempty⟩⟩
  choose! u hu hv hw using fun e (he : e ∈ F) => q.two_failure hj ht h.1 t keeps (hf he)
  choose! pay hp hs' hn using hw
  refine ⟨pay,fun _ => ht.ge,fun e he hi => (mem_sdiff.mp (hv e he)).2
    ((mem_filter.mp hi).2 _ (hu e he)),hp,hn,?_⟩
  intro p hm
  let G := F.filter fun e => pay e = p
  rcases G.eq_empty_or_nonempty with hg|⟨f,hf'⟩
  · change G.card ≤ 2
    simp [hg]
  obtain ⟨v,hv',hv''⟩ := q.omitted_terminal hj h hm
  have hn' (e) (he : e ∈ G) : q.U (u e) ≠ q.U v := by
    obtain ⟨he,eq⟩ := mem_filter.mp he
    intro eq'
    exact hs' e he (by rw [eq,q.U_inj eq']; exact hv')
  have hmem (e) (he : e ∈ G) : u f ∈ e := by
    have he' := (mem_filter.mp he).1
    have eq := q.two_other ht hv'' (hv _ (mem_filter.mp hf').1) (hv _ he') (hn' _ hf') (hn' _ he)
    rw [q.U_inj eq]
    exact hu e he'
  have joined : Paths.Search.joined H p := by
    induction p using Sym2.ind with
    | _ a b =>
      change (edgeGraph H).Reachable a b
      rw [h.1.reach]
      exact Adj.reachable (edgeGraph_adj.mpr ⟨(mem_sdiff.mp hm).1,
        (q.pool_ends (mem_sdiff.mp hm).1).1⟩)
  refine Paths.Search.two_per_terminal hmem joined fun e he => ?_
  obtain ⟨he,eq⟩ := mem_filter.mp he
  rw [← eq]
  exact hn e he

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.two_pairing
