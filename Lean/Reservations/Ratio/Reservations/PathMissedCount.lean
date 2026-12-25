import Reservations.PathMissed

/-! # An untested-edge count without suppressed graphs -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

theorem tree_positive (hj : J ∈ q.cyclic) (t : Forest T (q.blockEdges J))
    (hu : U ∈ J) : 1 ≤ q.valence T U := by
  have s : ({U} : Finset _) ⊂ J := by
    refine ⟨singleton_subset_iff.mpr hu,fun h => ?_⟩
    have h₁ := card_le_card h
    rw [card_singleton] at h₁
    have h₂ := (mem_filter.mp hj).2.size
    omega
  obtain ⟨X,hx,Y,hy,hxy,_⟩ := cross_of_connected
    (q.block_spanning (mem_filter.mp hj).1 t) s (singleton_nonempty _)
  obtain rfl := mem_singleton.mp hx
  rw [q.neighbor_valence t.sub]
  exact card_pos.mpr ⟨_,mem_filter.mpr ⟨hy,hxy⟩⟩

theorem flag_valence (hj : J ∈ q.cyclic) (h : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T) (hu : U ∈ J) :
    (q.flags H T U).card + 2*(if U ∈ q.ordinary then q.valence H U else 1) ≤
      2*q.valence T U := by
  have hm : q.valence H U ≤ q.valence T U := card_le_card (q.linksAt_mono keeps U)
  have hp := q.tree_positive hj t hu
  by_cases ho : U ∈ q.ordinary
  · have hh := q.ordinary_small hj h hu ho
    rw [ite_eq_left ho,flags]
    split
    · rename_i hh'
      have := hh'.2.resolve_left (by simp [ho])
      change q.valence H U + _ ≤ _
      omega
    rw [card_empty]
    omega
  rw [ite_eq_right ho,flags]
  split
  · change q.valence H U + _ ≤ _
    omega
  rw [card_empty]
  omega

theorem heavy_incidence (h : Forest H (q.heavyPool J)) :
    (∑ U ∈ J ∩ q.ordinary, q.valence H U) = H.card + (H ∩ q.insideLinks J).card := by
  have eq : ∀ e ∈ H, q.touchesIn (J ∩ q.ordinary) e =
      1 + if e ∈ q.insideLinks J then 1 else 0 := by
    intro e he
    have hp := h.sub he
    obtain ⟨_,i,j,rfl,ho,_⟩ := mem_filter.mp (mem_inter.mp hp).1
    obtain ⟨hf,hi,hj⟩ := q.block_mem.mp (mem_inter.mp hp).2
    have iff : s(i,j) ∈ q.insideLinks J ↔ q.U j ∈ q.ordinary := by
      rw [insideLinks,mem_filter,and_iff_right hp]
      refine ⟨fun h => h _ (Sym2.mem_iff.mpr (.inr rfl)),fun h k hk => ?_⟩
      rcases Sym2.mem_iff.mp hk with rfl|rfl
      · exact ho
      exact h
    simp [q.touches_pair (q.mem_F.mp hf).ne,hi,hj,ho,iff]
  rw [q.incidence_count,sum_congr rfl eq,sum_add_distrib,← card_filter,filter_mem_eq_inter]
  simp

theorem flag_total (h : Forest H (q.heavyPool J)) :
    (∑ U ∈ J, if U ∈ q.ordinary then q.valence H U else 1) =
      H.card + (H ∩ q.insideLinks J).card + (q.terminals J).card := by
  rw [← sum_filter_add_sum_filter_not J (fun U => U ∈ q.ordinary)]
  have hh := q.heavy_incidence h
  rw [← hh]
  have h₁ : (J.filter fun U => U ∈ q.ordinary) = J ∩ q.ordinary := filter_mem_eq_inter ..
  have h₂ : (J.filter fun U => U ∉ q.ordinary) = q.terminals J := by ext; simp [terminals]
  rw [h₁,h₂]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun _ hu => ite_eq_left (mem_inter.mp hu).2
  trans ∑ _ ∈ q.terminals J, 1
  · exact sum_congr rfl fun _ hu => ite_eq_right (mem_sdiff.mp hu).2
  simp

/-- If K is the number of completions and s the number of strings, at most
2(K+s−1) of the prescribed links are untested, including all leaf losses. -/
theorem missed_count (hj : J ∈ q.cyclic) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T) :
    (H \ q.trialEdges T J).card + 2 ≤
      2*((T \ H).card + (q.strings J).card) := by
  have he := (card_le_card (q.missed_flags hj h.1 t keeps)).trans card_biUnion_le
  have hh := sum_le_sum (s := J) (fun U hu => q.flag_valence hj h.1 t keeps hu)
  rw [sum_add_distrib,← mul_sum,q.flag_total h.1,← mul_sum,q.valence_sum t.sub] at hh
  have ht := q.basis_card (mem_filter.mp hj).1 t
  have ci := q.inside_count hj h
  have co : (q.terminals J).card + (J ∩ q.ordinary).card = J.card :=
    card_sdiff_add_card_inter ..
  have hK := card_sdiff_add_card_eq_card keeps
  omega

end Reservations.Bands.Region.Schedule
