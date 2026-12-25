import Reservations.PathLevels

/-!
# Maximum capped-mass forest and the integrated price of direct edges
The comparison forest carries all designated heavy edges. It can
depend only on the capped masses and these prescriptions, even if
the marks or star assignments are subsequently changed.
-/
noncomputable section
namespace Reservations.Paths.Graphic
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 2000000

variable {m : ℕ} {F H A T B S : Labels m} {h z b d : Vec m}
  {ι : Type*} {ℓ α β C k fee : ℝ}

structure Covers (T F H : Labels m) (z : Vec m) : Prop extends Forest T F where
  keeps : H ⊆ T
  best : ∀ A, Forest A F → H ⊆ A → (∑ e ∈ A \ H, z e) ≤ ∑ e ∈ T \ H, z e

theorem covering (hf : F ⊆ TSPGap.edgeFinset m) (hh : H ⊆ F) (ha : (edgeGraph H).IsAcyclic)
    (z : Vec m) : ∃ T, Covers T F H z := by
  let M := F.powerset.filter fun T => Forest T F ∧ H ⊆ T
  obtain ⟨A,hA,h⟩ := extend hf hh ha
  have hm (A) (ha : Forest A F) (hh : H ⊆ A) : A ∈ M :=
    mem_filter.mpr ⟨mem_powerset.mpr ha.sub,ha,hh⟩
  obtain ⟨T,ht,ht'⟩ := exists_max_image M (fun Q => ∑ e ∈ Q \ H, z e) ⟨A,hm _ hA h⟩
  obtain ⟨_,hT,hsub⟩ := mem_filter.mp ht
  exact ⟨T,hT,hsub,fun A h₁ h₂ => ht' _ (hm _ h₁ h₂)⟩

theorem Covers.direct (ht : Covers T F H z) (g : Setting F H S B) (h : Vec m)
    (M : Finset ι) (u : ι → ℝ) (hl : 0 ≤ ℓ)
    (hu : ∀ i ∈ M, 0 ≤ u i ∧ u i ≤ ℓ) (hh : ∀ e ∈ B, 0 ≤ h e ∧ h e ≤ ℓ)
    (hb : 0 ≤ β) (hz : ∀ e ∈ F, 0 ≤ z e) (he : ∀ e ∈ B, 0 ≤ b e)
    (hd : ∀ e ∈ S, d e ≤ z e) (hc : ∀ e ∈ S, d e ≤ C)
    (hm : ∀ e ∈ B, charge α β C (h e) ≤ z e+b e)
    (hp : ∀ t, 0 < t → t ≤ ℓ → k*count M u t ≤
      α*rank H (above B h t)+β*rank (H ∪ S) (above B h t)+fee) :
    k*(∑ i ∈ M, u i)+(∑ e ∈ S, d e) ≤
      (∑ e ∈ T \ H, z e)+(∑ e ∈ B, b e)+ℓ*fee := by
  obtain ⟨A,U,tw⟩ := g.twins h
  have hi := tw.integrate M u hl hu hh hp
  have hs := tw.supply hb hz he hd hc hm
  have ht' := ht.best A tw.first.toForest tw.first_sub
  linarith only [hi,hs,ht']

theorem Covers.rank_eq (ht : Covers T F H z) (hf : F ⊆ TSPGap.edgeFinset m) :
    ((T \ H).card:ℝ) = rank H F := by
  have hh : Forest H H :=
    ⟨Subset.rfl,isAcyclic_of_subset ht.keeps ht.acyclic,rfl⟩
  have hr := hh.count (ht.keeps.trans (ht.sub.trans hf))
  have ht' := ht.count hf
  have hc : ((T \ H).card:ℝ)+H.card = T.card := by
    exact_mod_cast card_sdiff_add_card_eq_card ht.keeps
  rw [rank,union_eq_right.mpr (ht.keeps.trans ht.sub)]
  linarith only [hr,ht',hc]

end Reservations.Paths.Graphic
