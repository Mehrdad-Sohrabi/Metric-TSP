import Reservations.PathTwoOffers

/-! # Disjoint accounting at ordinary children -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Route RecursiveTSP.Pricing Paths.Search
variable {e : Label q.final.card} {l : Label q.final.card → Label n} {A : Piece n}
  {ok : Piece n → Prop} {w : Vec n} {G : Edges n}

variable {L : Finset (Piece n)}

theorem ordinary_final : q.ordinary ⊆ q.final :=
  fun _ h => (mem_filter.mp (mem_filter.mp h).1).1

theorem ordinary_block (ho : U ∈ q.ordinary) : ∃ J ∈ q.cyclic, U ∈ J := by
  obtain ⟨_,_,J,hj,hb,hu,_⟩ := mem_filter.mp ho
  exact ⟨J,mem_filter.mpr ⟨hj,hb⟩,hu⟩

theorem ordinary_unique (hj : J ∈ q.blocks.blocks) (hl : L ∈ q.blocks.blocks)
    (hu : U ∈ J) (hu' : U ∈ L) (ho : U ∈ q.ordinary) : J = L := by
  obtain ⟨D,hd,huD⟩ := q.ordinary_block ho
  have h := (mem_filter.mp ho).1
  exact (q.only_block hj hd hu huD h).trans (q.only_block hl hd hu' huD h).symm

theorem ord_partition (h : L ⊆ q.ordinary) :
    q.blocks.blocks.biUnion (fun J => J ∩ L) = L := by
  ext U
  refine ⟨fun hu => ?_,fun hu => ?_⟩
  · obtain ⟨_,_,hh⟩ := mem_biUnion.mp hu
    exact (mem_inter.mp hh).2
  obtain ⟨J,hj,hU⟩ := q.ordinary_block (h hu)
  exact mem_biUnion.mpr ⟨J,(mem_filter.mp hj).1,mem_inter.mpr ⟨hU,hu⟩⟩

theorem ord_disjoint (h : L ⊆ q.ordinary) :
    (↑q.blocks.blocks : Set _).PairwiseDisjoint (fun J => J ∩ L) := by
  intro J hj D hd n
  exact disjoint_left.mpr fun _ hu hv => n (q.ordinary_unique hj hd (mem_inter.mp hu).1
    (mem_inter.mp hv).1 (h (mem_inter.mp hu).2))

theorem ord_sum (h : L ⊆ q.ordinary) (f : Piece n → ℝ) :
    (∑ J ∈ q.blocks.blocks, ∑ U ∈ J ∩ L, f U) = ∑ U ∈ L, f U := by
  rw [← sum_biUnion (q.ord_disjoint h),q.ord_partition h]

theorem ord_count (h : L ⊆ q.ordinary) :
    (∑ J ∈ q.blocks.blocks, (J ∩ L).card) = L.card := by
  rw [← card_biUnion (q.ord_disjoint h),q.ord_partition h]

theorem sum_pred {ι : Type} (S : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ S, (f i - 1)) ≤ (∑ i ∈ S, f i) - 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [sum_insert hi,sum_insert hi]
    omega

theorem due_total (G : Edges n) :
    (∑ J ∈ q.blocks.blocks, q.due G J) ≤ (q.oddAt G).card - 1 := by
  have h := sum_pred q.blocks.blocks (fun J => (J ∩ q.oddAt G).card)
  rw [q.ord_count (q.oddAt_sub G)] at h
  exact h

theorem loss_total : (∑ J ∈ q.blocks.blocks, q.blockLosses J) = q.QO :=
  q.ord_sum Subset.rfl q.loss

theorem extra_total :
    (∑ J ∈ q.blocks.blocks, q.overcharge J) = ∑ V ∈ q.final, q.heavyInc V :=
  (q.ord_sum Subset.rfl q.extra).trans q.extra_sum

theorem BlockKit.silent {q : Schedule R R.children} {D : Finset (Piece n)} {a b : Kit n}
    (h : q.BlockKit J G a) (k : q.BlockKit D G b)
    (hj : J ∈ q.blocks.blocks) (hd : D ∈ q.blocks.blocks) (hn : J ≠ D) :
    Silent b.1 a := by
  intro r hr i hi
  obtain ⟨U,hu,V,hv,_,he⟩ := k.location i hi
  obtain ⟨hs,ho⟩ := h.witness r hr
  have sep {Y} (hy : Y ∈ D) : Disjoint r.shore Y :=
    R.children_disjoint (q.final_sub (q.blocks.sub J hj hs)) (q.final_sub (q.blocks.sub D hd hy))
      (fun eq => hn (q.ordinary_unique hj hd hs (eq.symm ▸ hy) ho))
  exact absent (sep hu) (sep hv) he

end Reservations.Bands.Region.Schedule
