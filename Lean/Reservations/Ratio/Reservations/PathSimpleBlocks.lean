import Reservations.PathMarkComponents
import Reservations.PathOneExit
import Reservations.PathNullity
import Reservations.PathSelectedEdits

/-!
# Sections 6.4–6.5, active blocks outside the complex family

With at most one terminal, a marked terminal would contradict
handshaking. With two terminals and only one ordinary string,
each terminal sees at most one ordinary neighbor and at most one
other terminal. The heavy pool then has no omitted edge.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Reservations.Bands.Residual Route SimpleGraph Paths.Graphic
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J : Finset (Piece n)} {U : Piece n}

theorem lone_terminal (hj : J ∈ q.cyclic) (ht : (q.terminals J).card ≤ 1) :
    q.marked J = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro U hu
  have hm := q.mark_terminal_base J hu
  have he : q.uncounted J (q.height J U) = ∅ := by
    refine sdiff_eq_empty_iff_subset.mpr fun V hv => ?_
    rw [card_le_one.mp ht V hv U hm]
    exact mem_filter.mpr ⟨hu,le_rfl⟩
  have h₁ := q.terminals_even hj he
  have h₂ := card_pos.mpr ⟨U,hm⟩
  rw [Nat.even_iff] at h₁
  omega

theorem one_string_end (hj : J ∈ q.cyclic) (ht : (q.terminals J).card = 2)
    (hs : (q.strings J).card ≤ 1) (hu : U ∈ q.terminals J) :
    (usable R.graph J U ∩ q.ordinary).card ≤ 1 := by
  let A := J ∩ q.ordinary
  let C := cluster (core R.graph J) A
  have h {W} (hw : W ∈ usable R.graph J U ∩ q.ordinary) :
      C W ∈ q.strings J ∧ (W,U) ∈ q.ends J (C W) := by
    obtain ⟨hm,ho⟩ := mem_inter.mp hw
    have h₁ : W ∈ A := mem_inter.mpr ⟨(mem_usable.mp hm).1,ho⟩
    have h₂ : (core R.graph J).Adj U W :=
      (mem_filter.mp (show W ∈ J.filter ((core R.graph J).Adj U) by
        rw [core_neighbors]; exact hm)).2
    exact ⟨mem_image_of_mem C h₁,directed_mem.mpr ⟨cluster_self _ h₁,hu,h₂.symm⟩⟩
  refine card_le_one.mpr fun V hv W hw => ?_
  obtain ⟨ha,hV⟩ := h hv
  obtain ⟨hb,hW⟩ := h hw
  rw [card_le_one.mp hs _ hb _ ha] at hW
  obtain ⟨p,r,hn,he⟩ := q.string_ends hj ht.ge ha
  rw [he,mem_insert,mem_singleton] at hV hW
  rcases hV with hV|hV <;> rcases hW with hW|hW
  · exact congrArg Prod.fst (hV.trans hW.symm)
  · exact (hn (by rw [← hV,← hW])).elim
  · exact (hn (by rw [← hV,← hW])).elim
  exact congrArg Prod.fst (hV.trans hW.symm)

theorem simple_unmarked (hj : J ∈ q.cyclic) (hc : ¬q.complex J) :
    q.marked J = ∅ := by
  rcases le_or_gt (q.terminals J).card 1 with ht|ht
  · exact q.lone_terminal hj ht
  unfold complex at hc
  have he : (q.terminals J).card = 2 := by omega
  apply eq_empty_iff_forall_notMem.mpr
  intro U hu
  have hU := q.mark_terminal_base J hu
  have h₁ := q.one_string_end hj he (by omega) hU
  have h₂ : usable R.graph J U \ q.ordinary ⊆ (q.terminals J).erase U := by
    intro V hv
    obtain ⟨hm,ho⟩ := mem_sdiff.mp hv
    obtain ⟨hj,ha,_⟩ := mem_usable.mp hm
    exact mem_erase.mpr ⟨ha.ne.symm,mem_sdiff.mpr ⟨hj,ho⟩⟩
  have h₃ := card_le_card h₂
  rw [card_erase_of_mem hU] at h₃
  have h₄ := card_inter_add_card_sdiff (usable R.graph J U) q.ordinary
  have h₅ := (mem_filter.mp hu).2.2.2.1
  omega

theorem pool_size_le (hj : J ∈ q.cyclic) :
    (q.heavyPool J).card ≤ (J ∩ q.ordinary).card + (q.strings J).card := by
  have he : ∀ U ∈ J ∩ q.ordinary, q.valence (q.heavyPool J) U = 2 := by
    intro U hu
    obtain ⟨hu,ho⟩ := mem_inter.mp hu
    have eq : J.filter ((q.indexed (q.heavyPool J)).Adj U) = usable R.graph J U := by
      ext V
      rw [mem_filter]
      exact ⟨fun h => q.indexed_pool_core hj h.2,fun h =>
        ⟨(mem_usable.mp h).1,q.ordinary_link hj hu ho h⟩⟩
    rw [q.neighbor_valence (show q.heavyPool J ⊆ q.blockEdges J from inter_subset_right),eq]
    exact q.ordinary_degree (mem_filter.mp hj).1 hu ho
  have ht := q.pool_incidence (show q.heavyPool J ⊆ q.heavyPool J from Subset.rfl)
  obtain ⟨B,hb⟩ := q.first_basis J
  have hi := q.inside_count hj hb
  have hh := card_le_card (show B ∩ q.insideLinks J ⊆ q.heavyPool J ∩ q.insideLinks J from
    inter_subset_inter hb.1.sub Subset.rfl)
  rw [sum_congr rfl he,sum_const,smul_eq_mul] at ht
  omega

theorem simple_same (B : BlockTrees q) (hj : J ∈ q.cyclic)
    (ha : q.active J) (hc : ¬q.complex J) : B.tree J = B.heavy J := by
  have h := B.best J (mem_filter.mp hj).1
  have h₁ := q.completion_rank hj ha (B.basis _ (mem_filter.mp hj).1) h.toForest h.keeps
  have h₂ := card_sdiff_add_card_eq_card h.keeps
  unfold complex at hc
  exact (eq_of_subset_of_card_le h.keeps (by omega)).symm

theorem simple_skip (B : BlockTrees q) (hj : J ∈ q.cyclic)
    (ha : q.active J) (hc : ¬q.complex J) : q.skipSlots (B.heavy J) J = 0 := by
  unfold skipSlots
  split
  next ht =>
    have hj' := (mem_filter.mp hj).1
    have hh := B.basis J hj'
    have ht' := q.basis_card hj' (B.best J hj').toForest
    rw [q.simple_same B hj ha hc] at ht'
    have h₁ := q.pool_size_le hj
    have h₂ : (J ∩ q.ordinary).card + (q.terminals J).card = J.card :=
      card_inter_add_card_sdiff _ _
    unfold complex at hc
    have he := eq_of_subset_of_card_le hh.sub (by omega)
    rw [q.skipped_eq_omitted hj hh,poolOmitted,he,sdiff_self]
    rfl
  rfl

end Reservations.Bands.Region.Schedule
