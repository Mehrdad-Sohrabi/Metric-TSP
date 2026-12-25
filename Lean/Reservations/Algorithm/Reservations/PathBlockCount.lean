import Reservations.PathPrivateBill

/-! # Counting shared incidences, including the singleton components -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Exposure
variable {A B C D : Finset (Piece n)} {s t : Step n}

variable {P : Piece n → ℝ}
open BlockTrees

theorem frequency_sum (f : Piece n → ℝ) :
    (∑ J ∈ q.blocks.blocks, ∑ U ∈ J, f U) = ∑ U ∈ q.final, (q.frequency U:ℝ) * f U := by
  have he (U) : (q.frequency U:ℝ)*f U = ∑ J ∈ q.blocks.blocks, if U ∈ J then f U else 0 := by
    rw [frequency,← nsmul_eq_mul,← sum_const,memberOf,sum_filter]
  simp_rw [he]
  rw [sum_comm (s := q.final)]
  refine sum_congr rfl fun J hj => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (q.blocks.sub _ hj)]

theorem rank_frequencies :
    (∑ U ∈ q.final, ((q.frequency U:ℝ)-1)) =
    (q.blocks.blocks.card:ℝ) - q.pieces.card := by
  have hf := q.frequency_sum (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hf
  have he : (∑ J ∈ q.blocks.blocks, (((J.card-1:ℕ)):ℝ)) + (q.pieces.card:ℝ) = q.final.card := by
    unfold pieces
    exact_mod_cast q.blocks.rank
  have h : ∀ J ∈ q.blocks.blocks, ((J.card-1:ℕ):ℝ) = (J.card:ℝ)-1 :=
    fun J hj => by rw [Nat.cast_sub ((by decide : 1 ≤ 2).trans (q.blocks.size_two hj)),Nat.cast_one]
  rw [sum_congr rfl h,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,hf] at he
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith only [he]

theorem occurrence_paid (hx : x ∈ subtourLP n) (hp : q.Pays P) (hu : U ∈ q.final) :
    (q.frequency U:ℝ)*q.occurrenceCost P U ≤ P U + 2*((q.frequency U:ℝ)-1) := by
  rcases le_or_gt 2 (q.frequency U) with h|h
  · have hj : U ∈ q.joints := mem_filter.mpr ⟨hu,h⟩
    have h' : (2:ℝ) ≤ q.frequency U := by exact_mod_cast h
    have hh : leafAllowance x U ≤ 1 := min_le_left _ _
    rw [occurrenceCost,ite_eq_left hj,jointPay]
    linarith only [hp.shared U hj,mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hh)]
  have hn : U ∉ q.joints := fun hu => h.not_ge (mem_filter.mp hu).2
  rw [occurrenceCost,ite_eq_right hn]
  rcases (by omega : q.frequency U = 0 ∨ q.frequency U = 1) with hz|hz
  · rw [hz,Nat.cast_zero]
    linarith only [q.absent_two hx hu hz,hp.covers U hu]
  rw [hz,Nat.cast_one,one_mul,sub_self,mul_zero,add_zero]

theorem occurrence_bound (hx : x ∈ subtourLP n) (hh : q.HasComplex) (hp : q.Pays P) :
    q.terminalRank + q.QC + 2*(q.pieces.card:ℝ) ≤ ∑ U ∈ q.final, P U := by
  have h₁ := sum_le_sum (s := q.blocks.blocks) fun _ hj => q.block_payment hx hh hp hj
  have h₂ := sum_le_sum (s := q.final) fun _ hu => q.occurrence_paid hx hp hu
  rw [q.frequency_sum,sum_add_distrib,sum_add_distrib,q.hard_total,q.rank_all,
    sum_const,nsmul_eq_mul] at h₁
  rw [sum_add_distrib,← mul_sum,q.rank_frequencies] at h₂
  linarith only [h₁,h₂]

theorem no_complex (hh : ¬q.HasComplex) : q.terminalRank = 0 ∧ q.QC = 0 := by
  rw [← q.rank_all,← q.hard_total]
  exact ⟨sum_eq_zero fun J hj => q.rank_off hj (fun h => hh ⟨J,h⟩),
    sum_eq_zero fun J hj => q.hard_off hj (fun h => hh ⟨J,h⟩)⟩

def creation := ∑ s ∈ q.steps, (s.increase R:ℝ)

theorem creation_nn : 0 ≤ q.creation := sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem terminal_budget (hx : x ∈ subtourLP n) (hp : q.Pays P) :
    q.terminalRank + q.QC + 2*q.creation ≤
    q.D + ∑ U ∈ q.final, (P U - q.loss U) := by
  by_cases hh : q.HasComplex
  · rw [sum_sub_distrib,creation]
    linarith only [q.occurrence_bound hx hh hp,q.piece_count,
      show (∑ U ∈ q.final, q.loss U)-2 ≤ q.D from le_max_left _ _]
  obtain ⟨ht,hq⟩ := q.no_complex hh
  rw [ht,hq,zero_add,zero_add,creation]
  exact le_add_of_le_of_nonneg (by linarith only [q.components hx])
    (sum_nonneg fun U hu => sub_nonneg.mpr (hp.covers U hu))

end Reservations.Bands.Region.Schedule
