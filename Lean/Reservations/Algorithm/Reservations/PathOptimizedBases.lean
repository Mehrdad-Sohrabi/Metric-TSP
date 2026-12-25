import Reservations.PathBaseExchange

/-!
# Section 6, exchanges within the heavy components

A covering tree can optimize the heavy basis subject to retaining every
ordinary–ordinary prescription. It costs no more than any admissible
exchange, and all completion ranks and capped completion masses are
unchanged. This is the spanning-tree comparison at the end of Section 6.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.BlockTrees
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
set_option maxHeartbeats 2600000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  (B A : BlockTrees q)

def completionCap (J) := ∑ e ∈ B.tree J \ B.heavy J, q.cap e

theorem completion_exact (J) : B.completionLoss J = B.remainingRank J - B.completionCap J := by
  rw [completionLoss,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem completion_cap_same (hj : J ∈ q.blocks.blocks) :
    B.completionCap J = A.completionCap J :=
  (B.best J hj).same_completion (A.best J hj) ((q.block_sub J).trans q.F_sub)
    inter_subset_right (B.basis J hj) (A.basis J hj)

theorem completion_rank_same (hj : J ∈ q.blocks.blocks) :
    B.remainingRank J = A.remainingRank J := by
  have h := (q.block_sub J).trans q.F_sub
  have ht := (B.best J hj).toForest.equal_card (A.best J hj).toForest h
  have hh := (B.basis J hj).equal_card (A.basis J hj) (inter_subset_right.trans h)
  rw [remainingRank,remainingRank,card_sdiff_of_subset (B.best _ hj).keeps,
    card_sdiff_of_subset (A.best _ hj).keeps,ht,hh]

theorem completion_same (hj : J ∈ q.blocks.blocks) :
    B.completionLoss J = A.completionLoss J := by
  rw [B.completion_exact,A.completion_exact,B.completion_rank_same A hj,B.completion_cap_same A hj]

def locked (J) := B.heavy J ∩ q.insideLinks J

/-- Only edges with two ordinary endpoints must remain after an exchange. -/
structure Optimizes (B A : BlockTrees q) : Prop where
  preserve : ∀ J ∈ q.blocks.blocks, B.locked J ⊆ A.heavy J
  best : ∀ J ∈ q.blocks.blocks, ∀ H, Forest H (q.heavyPool J) → B.locked J ⊆ H →
    (∑ e ∈ H, q.cap e) ≤ ∑ e ∈ A.heavy J, q.cap e

theorem optimize : ∃ A : BlockTrees q, B.Optimizes A := by
  have one (J) (hj : J ∈ q.blocks.blocks) :
      ∃ K, Forest K (q.heavyPool J) ∧ B.locked J ⊆ K ∧
        ∀ H, Forest H (q.heavyPool J) → B.locked J ⊆ H →
          (∑ e ∈ H, q.cap e) ≤ ∑ e ∈ K, q.cap e := by
    let S := (q.heavyPool J).powerset.filter fun H =>
      Forest H (q.heavyPool J) ∧ B.locked J ⊆ H
    have mem (H) (hf : Forest H (q.heavyPool J)) (hk : B.locked J ⊆ H) : H ∈ S :=
      mem_filter.mpr ⟨mem_powerset.mpr hf.sub,hf,hk⟩
    obtain ⟨K,hk,hb⟩ := S.exists_max_image (fun H => ∑ e ∈ H, q.cap e)
      ⟨B.heavy J,mem _ (B.basis J hj) inter_subset_left⟩
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hk
    exact ⟨K,h₁,h₂,fun H hf he => hb H (mem H hf he)⟩
  choose! K hk using one
  obtain ⟨A,he⟩ := q.extend_bases K (fun J hj => (hk J hj).1)
  refine ⟨A,?_⟩
  constructor
  · rw [he]
    exact fun J hj => (hk J hj).2.1
  rw [he]
  exact fun J hj => (hk J hj).2.2

variable {B A}

theorem Optimizes.exchanged (h : B.Optimizes A) (hj : J ∈ q.blocks.blocks)
    {H : Labels q.final.card} (hh : Forest H (q.heavyPool J)) (hk : B.locked J ⊆ H) :
    A.prescribedLoss J ≤ ∑ e ∈ H, (1-q.cap e) := by
  have he := (A.basis J hj).equal_card hh
    (inter_subset_right.trans ((q.block_sub J).trans q.F_sub))
  rw [prescribedLoss,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,he]
  exact sub_le_sub_left (h.best J hj H hh hk) _

theorem Optimizes.improves (h : B.Optimizes A) (hj : J ∈ q.blocks.blocks) :
    A.prescribedLoss J ≤ B.prescribedLoss J :=
  h.exchanged hj (B.basis J hj) inter_subset_left

theorem Optimizes.compare (h : B.Optimizes A) (hj : J ∈ q.blocks.blocks) :
    A.loss J ≤ B.loss J := by
  rw [A.loss_split hj,B.loss_split hj,A.completion_same B hj]
  exact add_le_add (h.improves hj) le_rfl

end Reservations.Bands.Region.Schedule.BlockTrees
