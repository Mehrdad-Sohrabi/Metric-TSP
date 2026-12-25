import Reservations.PathPriceRun

/-!
# Matching the locked edges of the pricing and covering forests

Every inside link has the same end price. The entire chosen basis of
inside links can therefore be taken first, independently of the book.
This only fixes ties in the auxiliary search used by the analysis.
-/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Polygon.Problem Paths.Search Paths.Graphic Paths.Global
set_option maxHeartbeats 2400000
set_option maxRecDepth 8200

private theorem pricing_basis {m : ℕ} {F I H : Labels m} (hf : F ⊆ TSPGap.edgeFinset m)
    (p : Vec m) (he : below F p 0 = I) (ht : ∀ e ∈ I, p e = -1) (ha : Forest H I) :
    ∃ T, SearchTree F p T ∧ T ∩ I = H := by
  have inside : I ⊆ F := by rw [← he]; exact filter_subset _ _
  have keep := ha.sub.trans inside
  let S := F.powerset.filter (fun X => X = F ∨ ∃ t, X = below F p t)
  have hs : F ∈ S := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,.inl rfl⟩
  have hh (t : ℝ) : below F p t ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),.inr ⟨t,rfl⟩⟩
  have sub X (h : X ∈ S) : X ⊆ F := mem_powerset.mp (mem_filter.mp h).1
  have chain : comparable S := by
    intro A hA B hB
    rcases (mem_filter.mp hA).2 with rfl|⟨t,rfl⟩
    · exact .inr (sub _ hB)
    rcases (mem_filter.mp hB).2 with rfl|⟨u,rfl⟩
    · exact .inl (sub _ hA)
    rcases le_total t u with h|h
    · exact .inl (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans_le ‹t ≤ u›⟩)
    exact .inr (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans_le ‹u ≤ t›⟩)
  have comp (A) (hA : A ∈ S) : H ⊆ A ∨ A ⊆ H := by
    rcases (mem_filter.mp hA).2 with rfl|⟨t,rfl⟩
    · exact .inl keep
    rcases lt_or_ge (-1) t with h|h
    · exact .inl (fun e hy => mem_filter.mpr ⟨keep hy,by rw [ht e (ha.sub hy)];exact h⟩)
    right
    intro e hE
    obtain ⟨hF,lt⟩ := mem_filter.mp hE
    have hI : e ∈ I := by rw [← he]; exact mem_filter.mpr ⟨hF,by linarith⟩
    rw [ht _ hI] at lt
    exact False.elim (h.not_gt lt)
  have cmp : comparable (insert H S) := by
    intro A hA B hB
    rcases mem_insert.mp hA with rfl|Ain <;> rcases mem_insert.mp hB with rfl|Bin
    · exact .inl Subset.rfl
    · exact comp _ Bin
    · exact (comp _ Ain).symm
    exact chain _ Ain _ Bin
  have sub' : ∀ A ∈ insert H S, A ⊆ F := by
    intro A hA
    rcases mem_insert.mp hA with rfl|hA
    · exact keep
    exact sub _ hA
  obtain ⟨T,hT,span⟩ := Paths.Graphic.chain hf (mem_insert_of_mem hs) sub' cmp
  have want : Forest (T ∩ H) H := hT.restrict (span H (mem_insert_self ..))
  have full : Forest H H := ⟨Subset.rfl,ha.acyclic,rfl⟩
  have eq := eq_of_subset_of_card_le want.sub (full.equal_card want (keep.trans hf)).le
  have hsub : H ⊆ T := fun _ h => (mem_inter.mp (eq.symm ▸ h : _ ∈ T ∩ H)).1
  have sp : spans T I := by rw [← he]; exact span _ (mem_insert_of_mem (hh 0))
  refine ⟨T,⟨hT.sub,hT.acyclic,hT.reach,fun t => span _ (mem_insert_of_mem (hh t))⟩,?_⟩
  exact (eq_of_subset_of_card_le (subset_inter hsub ha.sub)
    ((hT.restrict sp).equal_card ha (inside.trans hf)).le).symm

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} (A : q.BlockTrees)

theorem BlockTrees.ordered_like (ha : A.Priority) (hx : x ∈ subtourLP n)
    (hq : q.Full) (Q : Book q.F q.U) :
    ∃ B : q.BlockTrees, B.Ordered Q ∧
      ∀ J ∈ q.blocks.blocks, B.locked J = A.locked J := by
  have localBasis (J) (hj : J ∈ q.blocks.blocks) :
      ∃ T, SearchTree (q.heavyPool J) (q.endPrice Q J) T ∧ T ∩ q.insideLinks J = A.locked J :=
    pricing_basis (inter_subset_right.trans ((q.block_sub J).trans q.F_sub)) _
      (q.first_layer Q hx hq J) (fun e he => by rw [endPrice,ite_eq_left he])
      ((ha J hj).1.restrict (ha J hj).2)
  choose! T hT lock using localBasis
  obtain ⟨B,hB⟩ := q.extend_bases T
    (fun J hj => ⟨(hT J hj).sub,(hT J hj).forest,(hT J hj).complete⟩)
  refine ⟨B,fun J hj => ?_,fun J hj => ?_⟩
  · rw [hB]
    exact hT J hj
  rw [locked,hB,lock J hj]

theorem PriceSeed.run_like (S : q.PriceSeed) (ha : A.Priority) (hx : x ∈ subtourLP n)
    (hq : q.Full) : ∃ B : q.BlockTrees, ∃ P : PriceRun S B,
      P.Bound ∧ ∀ J ∈ q.blocks.blocks, B.locked J = A.locked J := by
  obtain ⟨B,hB,lock⟩ := A.ordered_like ha hx hq S.book
  obtain ⟨g,T,l,hT,hs,hl,h⟩ := B.priced_tree hx hq paper_stop_le S.chords S.tracking S.nonneg
  exact ⟨B,⟨T,l,g,hB,hT,hs,hl⟩,h,lock⟩

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BlockTrees.ordered_like
#print axioms Reservations.Bands.Region.Schedule.PriceSeed.run_like

