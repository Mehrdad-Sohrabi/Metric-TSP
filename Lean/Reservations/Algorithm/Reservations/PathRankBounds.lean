import Reservations.PathRankGreedy

/-!
# Relative ranks and priority comparisons
-/
noncomputable section
namespace Reservations.Paths.Graphic
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1800000

variable {m : ℕ} {F T H L A B S : Labels m} {h : Vec m}

theorem relative_bound (hf : F ⊆ TSPGap.edgeFinset m)
    (hh : H ⊆ F) (hb : B ⊆ F) (hd : Disjoint H B) (ha : (edgeGraph H).IsAcyclic)
    (ht : (edgeGraph T).IsAcyclic) (hsub : H ⊆ T) :
    ((T ∩ B).card:ℝ) ≤ rank H B := by
  have hu : (edgeGraph (H ∪ (T ∩ B))).IsAcyclic :=
    isAcyclic_of_subset (union_subset hsub inter_subset_left) ht
  have hs : H ∪ (T ∩ B) ⊆ H ∪ B := union_subset_union Subset.rfl inter_subset_right
  have h₁ := rank_le ((union_subset hh hb).trans hf) hs hu
  rw [card_union_of_disjoint (hd.mono_right inter_subset_right),Nat.cast_add] at h₁
  have h₂ := Forest.count (show Forest H H from ⟨Subset.rfl,ha,rfl⟩) (hh.trans hf)
  rw [rank]
  linarith only [h₁,h₂]

theorem Greedy.prefix_card (ht : Greedy T F H B L h)
    (hf : F ⊆ TSPGap.edgeFinset m) (hh : H ⊆ F) (hb : B ⊆ F) (hd : Disjoint H B) (x : ℝ) :
    ((above (T ∩ B) h x).card:ℝ) = rank H (above B h x) := by
  have hx : above B h x ⊆ B := filter_subset _ _
  have he : above (T ∩ B) h x = T ∩ above B h x := by
    ext e
    simp [above,and_assoc]
  rw [he]
  exact ht.toForest.relative hf hh (hx.trans hb) ht.pre (ht.level x) (hd.mono_right hx)

theorem contract_le (hf : F ⊆ TSPGap.edgeFinset m) (hh : H ∪ S ⊆ F) (hb : B ⊆ F)
    (hd : Disjoint (H ∪ S) B) (ha : (edgeGraph (H ∪ S)).IsAcyclic) :
    rank (H ∪ S) B ≤ rank H B := by
  obtain ⟨T,ht⟩ := greedy hf (union_subset hh hb) Subset.rfl (fun _ => 0)
  have hs := ht.toForest.contains hf hh ht.pre ha
  rw [← ht.toForest.relative hf hh hb ht.pre ht.all hd]
  exact relative_bound hf (subset_union_left.trans hh) hb (hd.mono_left subset_union_left)
    (isAcyclic_of_subset subset_union_left ha) ht.acyclic (subset_union_left.trans hs)

theorem order_stat (A B : Labels m) (h : Vec m)
    (hh : ∀ t, ((above A h t).card:ℝ) ≤ (above B h t).card)
    (f : ℝ → ℝ) (hm : Monotone f)
    (ha : ∀ e ∈ A, 0 ≤ f (h e)) (hb : ∀ e ∈ B, 0 ≤ f (h e)) :
    ∑ e ∈ A, f (h e) ≤ ∑ e ∈ B, f (h e) := by
  let c : Vec m := fun e => f (h e)
  let S := (A ∪ B).image c
  have hs (t) (ht : t ∈ S) : 0 ≤ t := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    exact (mem_union.mp he).elim (ha e) (hb e)
  obtain ⟨w,hw,hl⟩ := finite_layers S hs
  have h₁ := layer_sum (c:=c) (E:=A) hl
    (fun e he => mem_image_of_mem c (mem_union.mpr (.inl he))) (fun _ => 1)
  have h₂ := layer_sum (c:=c) (E:=B) hl
    (fun e he => mem_image_of_mem c (mem_union.mpr (.inr he))) (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h₁ h₂
  change (∑ e ∈ A, c e) ≤ ∑ e ∈ B, c e
  rw [← h₁,← h₂]
  refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (hw t ht)
  by_cases hn : (above A c t).Nonempty
  · obtain ⟨e,he,hmin⟩ := exists_min_image _ h hn
    have hs₁ : above A c t ⊆ above A h (h e) := fun _ hf =>
      mem_filter.mpr ⟨(mem_filter.mp hf).1,hmin _ hf⟩
    have hs₂ : above B h (h e) ⊆ above B c t := fun _ hf =>
      mem_filter.mpr ⟨(mem_filter.mp hf).1,(mem_filter.mp he).2.trans (hm (mem_filter.mp hf).2)⟩
    exact (Nat.cast_le.mpr (card_le_card hs₁)).trans
      ((hh _).trans (Nat.cast_le.mpr (card_le_card hs₂)))
  change ((above A c t).card:ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
  exact Nat.cast_nonneg _

end Reservations.Paths.Graphic
