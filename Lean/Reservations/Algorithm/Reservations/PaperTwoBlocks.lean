import Reservations.PaperExclusion112

/-!
# The two blocking witnesses for the counts 66 and 132 of §13

The product rule forces both witness selections. Before the two
designations are exposed, a lower slot can block the upper selection.
Its partner can separately block the lower selection. The two deductions
are disjoint, so their probabilities add.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

/-- A slot below a mark's owner that causes the common exclusion. -/
def BlocksAt (T : PaperTests J A) (j t : J) (c : Bool) : Prop :=
  D.ht t < D.ht j ∧ ({D.value t c} : Finset A) ∈ T.excl j

omit [Fintype J] in
theorem blocks_out (T : PaperTests J A) {j t : J} {c : Bool} (h : D.BlocksAt T j t c)
    (x : Mask A) (s : J → Bool) (b : Bool)
    (blocked : D.FallsR (D.paperRule T) x s (D.value t c)) :
    ¬ D.AllowedAt (D.paperRule T) x s j b := by
  intro yes
  apply yes.2.2.1 _ h.2
  rw [Finset.coe_singleton,Set.singleton_subset_iff]
  have low : D.Below (D.ht j) (D.value t c) := fun l hl => (D.top t c).1 l (h.1.trans_le hl)
  exact (D.stableR _ x s low (D.bound j).le).mp blocked

theorem blocks_pair (T : PaperTests J A) (P : D.DescentA T)
    {j t : J} {c : Bool} (q : D.SinglePair j)
    (below : D.ht t < D.ht q.i) (hp : D.BlocksAt T q.k t c)
    (both : Bool) (ha : both = true → D.BlocksAt T q.i t (!c))
    (x : Mask A) :
    4*D.massR (D.paperRule T) x (D.mark j) ≤
      miss (D.mark q.k) x * (miss (D.mark q.i) x *
        (samples J - D.massR (D.paperRule T) x (D.value t c) -
          (if both then D.massR (D.paperRule T) x (D.value t (!c)) else 0))) := by
  let ok := D.paperRule T
  let W := fun s => D.FallsR ok x s (D.value t c)
  let U := fun s => D.FallsR ok x s (D.value t (!c))
  let loss := fun s => (1-ind (W s))*ind (D.FallsR ok x s (D.value q.i q.b))
  have hmark := q.pair.trans (add_comm _ _)
  have hr : D.value q.k q.c + D.value q.i q.b ∈ P.H := hmark ▸ P.marks j
  have step₁ : 2 * D.massR ok x (D.mark j) ≤
      miss (D.mark q.k) x * ∑ s, loss s := by
    rw [hmark,D.mass_pairR _ x _ q.k,mul_sum]
    apply sum_le_sum
    intro s _
    have low : D.Below (D.ht q.k) (D.value q.i q.b) :=
      fun l hl => (D.top q.i q.b).1 l (q.earlier.trans_le hl)
    rw [D.productM x s P.toDescentM T P.hopp q.c q.b q.earlier hr,
      D.productM x (flip q.k s) P.toDescentM T P.hopp q.c q.b q.earlier hr,
      D.flip_lowerR _ x s q.k low,ind_and,ind_and,← add_mul,D.slot_pairedR]
    unfold loss
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (ind_nonneg _)
    by_cases h : W s
    · rw [ind_oneP h,sub_self,mul_zero,ind_zeroP (D.blocks_out T hp x s _ h)]
    rw [ind_zeroP h,sub_zero,mul_one]
    exact ind_imp fun h => h.1
  have step₂ : 2 * (∑ s, loss s) ≤ miss (D.mark q.i) x *
      (samples J - D.massR ok x (D.value t c) -
        (if both then D.massR ok x (D.value t (!c)) else 0)) := by
    have E : (if both then D.massR ok x (D.value t (!c)) else 0) =
        ∑ s, (if both then ind (U s) else 0) := by
      cases both <;> simp [massR,U]
    have F : (∑ s, (loss s + loss (flip q.i s))) = 2 * (∑ s, loss s) := by
      have hf : (∑ s, loss (flip q.i s)) = ∑ s, loss s := (flipEquiv q.i).sum_comp loss
      rw [sum_add_distrib,hf,two_mul]
    rw [← F,E,massR,← sum_oneP,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro s _
    have low : D.Below (D.ht q.i) (D.value t c) := fun l hl => (D.top t c).1 l (below.trans_le hl)
    have flipW : W (flip q.i s) ↔ W s := D.flip_lowerR _ x s q.i low
    simp only [loss,flipW,← mul_add,D.slot_pairedR]
    by_cases h : W s
    · have no : ¬ U s := by
        intro h'
        have he := ((D.slotR_iff ok x s t c).mp h).2.symm.trans
          ((D.slotR_iff ok x s t (!c)).mp h').2
        cases c <;> contradiction
      unfold W at h
      simp [ind,h,no,W]
    rw [ind_zeroP h,sub_zero,one_mul]
    by_cases hu : both = true ∧ U s
    · rw [ite_eq_left hu.1,ind_oneP hu.2,sub_self,mul_zero,
        ind_zeroP (D.blocks_out T (ha hu.1) x s _ hu.2)]
    have e : (if both then ind (U s) else 0) = 0 := by
      split
      next h => exact ind_zeroP (fun u => hu ⟨h,u⟩)
      rfl
    rw [e,sub_zero,mul_one]
    exact ind_imp fun h => h.1
  have k := mul_le_mul_of_nonneg_left step₂ (miss_bounds (D.mark q.k) x).1
  change 4*D.massR ok x (D.mark j) ≤ _
  unfold ok at k step₁ ⊢
  linarith only [k,step₁]

end Reservations.Selection.System
