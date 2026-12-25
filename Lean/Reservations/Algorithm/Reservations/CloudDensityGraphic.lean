import Reservations.CloudDensityCover
import Reservations.CloudKruskal

/-! # Contracted graphic rank for the density comparison

We use one labelled representative per remaining string. The initial
set of edges H may itself contain cycles. -/
noncomputable section
namespace Reservations.Paths.Graphic
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Density
set_option maxHeartbeats 2000000
variable {m : ℕ} {H E S A T F : Labels m}

theorem Forest.relative_upper (ht : Forest T F) (hf : F ⊆ TSPGap.edgeFinset m)
    (hs : H ∪ S ⊆ F) (hp : spans T H) (hd : Disjoint H S) :
    ((T ∩ S).card:ℝ) ≤ rank H S := by
  have hh := (ht.restrict hp).count ((subset_union_left.trans hs).trans hf)
  have hu := rank_le (hs.trans hf) (inter_subset_right (s₁:=T) (s₂:=H ∪ S))
    (isAcyclic_of_subset inter_subset_left ht.acyclic)
  rw [inter_union_distrib_left,card_union_of_disjoint
    (hd.mono inter_subset_right inter_subset_right),Nat.cast_add] at hu
  unfold rank
  linarith only [hh,hu]

theorem relative_pair (hf : H ∪ E ⊆ TSPGap.edgeFinset m) (hd : Disjoint H E)
    (hs : S ⊆ E) : ∃ T, ((T ∩ S).card:ℝ) = rank H S ∧ ((T ∩ E).card:ℝ) = rank H E := by
  obtain ⟨T,g⟩ := greedy (H:=H) (B:=S) (L:=H ∪ E) hf
    (union_subset_union_right hs) Subset.rfl (fun _ => 0)
  exact ⟨T,g.toForest.relative hf subset_union_left (hs.trans subset_union_right)
    g.pre g.all (hd.mono_right hs),
    g.toForest.relative hf subset_union_left subset_union_right g.pre g.mid hd⟩

theorem relative_diminishing (hf : H ∪ E ⊆ TSPGap.edgeFinset m) (hd : Disjoint H E)
    (hs : S ⊆ E) (ha : A ⊆ E) :
    rank H (S ∪ A) + rank H (S ∩ A) ≤ rank H S + rank H A := by
  have u := union_subset hs ha
  obtain ⟨T,g⟩ := greedy (H:=H) (B:=S ∩ A) (L:=H ∪ (S ∪ A)) hf
    (union_subset_union_right (inter_subset_left.trans subset_union_left))
    (union_subset_union_right u) (fun _ => 0)
  have h₁ := g.toForest.relative hf subset_union_left (u.trans subset_union_right)
    g.pre g.mid (hd.mono_right u)
  have h₂ := g.toForest.relative hf subset_union_left
    (inter_subset_left.trans (hs.trans subset_union_right)) g.pre g.all
    (hd.mono_right (inter_subset_left.trans hs))
  have h₃ := g.toForest.relative_upper hf (union_subset_union_right hs) g.pre (hd.mono_right hs)
  have h₄ := g.toForest.relative_upper hf (union_subset_union_right ha) g.pre (hd.mono_right ha)
  rw [← h₁,← h₂,← Nat.cast_add,inter_union_distrib_left,
    show T ∩ (S ∩ A) = T ∩ S ∩ (T ∩ A) by ext; simp only [mem_inter]; tauto,
    card_union_add_card_inter,Nat.cast_add]
  exact add_le_add h₃ h₄

theorem relative_ceiling (hf : H ∪ E ⊆ TSPGap.edgeFinset m) (hd : Disjoint H E)
    (hs : S ⊆ E) :
    rank H E - rank H S ≤ (E.card:ℝ) - S.card := by
  obtain ⟨T,h₁,h₂⟩ := relative_pair hf hd hs
  have sub : T ∩ S ⊆ T ∩ E := inter_subset_inter Subset.rfl hs
  have de : (T ∩ E) \ (T ∩ S) ⊆ E \ S := by
    intro e h
    obtain ⟨h,h'⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun z => h' (mem_inter.mpr ⟨(mem_inter.mp h).1,z⟩)⟩
  have bound := (Nat.cast_le (α:=ℝ)).mpr (card_le_card de)
  linarith only [h₁,h₂,bound,card_decomposition sub,card_decomposition hs]

theorem graphic_bounds (hf : H ∪ E ⊆ TSPGap.edgeFinset m) (hd : Disjoint H E) :
    RankBounds E (rank H) 0 1 := by
  refine ⟨by simp [rank],?_,?_,fun _ hs _ ha => relative_diminishing hf hd hs ha⟩
  · intro S hs
    obtain ⟨T,h,_⟩ := relative_pair hf hd hs
    rw [zero_mul,← h]
    exact Nat.cast_nonneg _
  intro S hs
  rw [one_mul]
  exact relative_ceiling hf hd hs

end Reservations.Paths.Graphic
