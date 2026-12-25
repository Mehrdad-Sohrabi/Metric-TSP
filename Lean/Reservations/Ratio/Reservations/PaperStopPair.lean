import Reservations.PaperLowerBlock

/-!
# A single blocking witness at either member of a representation

Before drawing its mask bits, fix the common blocking slot. The loss
can occur only if both witness selections survive the blocking test.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1500000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

theorem stop_pair (T : PaperTests J A) (P : D.DescentA T)
    {j t : J} {c : Bool} (q : D.SinglePair j)
    (below : D.ht t < D.ht q.i)
    (stop : D.Stops T q.k q.c t c ∨ D.Stops T q.i q.b t c)
    (x : Mask A) :
    4*D.massR (D.paperRule T) x (D.mark j) +
      miss (D.mark q.k) x * miss (D.mark q.i) x * D.massR (D.paperRule T) x (D.value t c) ≤
      miss (D.mark q.k) x * miss (D.mark q.i) x * samples J := by
  let ok := D.paperRule T
  let W := fun s => D.FallsR ok x s (D.value t c)
  let Y := fun s => ind (D.FallsR ok x s (D.value q.i q.b))
  let cost := fun s => (1-ind (W s))*Y s
  have hmark := q.pair.trans (add_comm _ _)
  have hr : D.value q.k q.c + D.value q.i q.b ∈ P.H := hmark ▸ P.marks j
  rcases stop with hp|ha
  · have step₁ : 2 * D.massR ok x (D.mark j) ≤
        miss (D.mark q.k) x * ∑ s, cost s := by
      rw [hmark,D.mass_pairR _ x _ q.k,mul_sum]
      apply sum_le_sum
      intro s _
      have low : D.Below (D.ht q.k) (D.value q.i q.b) :=
        fun l hl => (D.top q.i q.b).1 l (q.earlier.trans_le hl)
      rw [D.productM x s P.toDescentM T P.hopp q.c q.b q.earlier hr,
        D.productM x (flip q.k s) P.toDescentM T P.hopp q.c q.b q.earlier hr,
        D.flip_lowerR _ x s q.k low,ind_and,ind_and,← add_mul,D.slot_pairedR]
      unfold cost Y
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (ind_nonneg _)
      by_cases h : W s
      · have no : ¬D.AllowedAt ok x s q.k q.c := by
          have lt := below.trans q.earlier
          rcases hp with e|e
          · exact D.blocks_out T ⟨lt,e⟩ x s q.c h
          intro acc
          have hw : D.Below (D.ht q.k) (D.value t c) :=
            fun l hl => (D.top t c).1 l (lt.trans_le hl)
          exact acc.2.2.2.1 _ e ((D.stableR _ x s hw (D.bound q.k).le).mp h)
        rw [ind_oneP h,sub_self,mul_zero,ind_zeroP no]
      rw [ind_zeroP h,sub_zero,mul_one]
      exact ind_imp fun h => h.1
    have step₂ : 2 * (∑ s, cost s) ≤ miss (D.mark q.i) x *
        (samples J - D.massR ok x (D.value t c)) := by
      have F : (∑ s, (cost s + cost (flip q.i s))) = 2 * (∑ s, cost s) := by
        have hf : (∑ s, cost (flip q.i s)) = ∑ s, cost s := (flipEquiv q.i).sum_comp cost
        rw [sum_add_distrib,hf,two_mul]
      rw [← F,massR,← sum_oneP,← sum_sub_distrib,mul_sum]
      apply sum_le_sum
      intro s _
      have low : D.Below (D.ht q.i) (D.value t c) :=
        fun l hl => (D.top t c).1 l (below.trans_le hl)
      have flipW : W (flip q.i s) ↔ W s := D.flip_lowerR _ x s q.i low
      simp only [cost,Y,flipW,← mul_add,D.slot_pairedR]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (ind_imp fun h => h.1) (sub_nonneg.mpr (ind_le_one _))
    have k := mul_le_mul_of_nonneg_left step₂ (miss_bounds (D.mark q.k) x).1
    unfold ok at k step₁
    linarith only [k,step₁]
  · have h1 := D.mass_productM x P.toDescentM T P.hopp q.c q.b q.earlier hr
    have h2 := mul_le_mul_of_nonneg_left (D.stop_slot T below ha x) (miss_bounds (D.mark q.k) x).1
    rw [hmark]
    linarith only [h1,h2]

end Reservations.Selection.System
