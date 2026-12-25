import Reservations.DonorNextDoubleHigh
import Reservations.PrimaryLocalSingleHigh
/-! # §13. An unowned upper single has no strict component
Use just the active triple outside actual coverage. The upper charge
is at most 768 over all sixteen linear forms and the fresh lift.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.OneHigh
open Finset Parity Classical LocalBits UpperPanel FixedShares.PortLaw
set_option maxHeartbeats 4300000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A R : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family} {x : Mask A} {s : J → Bool}
    (B : RowPair D (row q)) (reg : D.Regular) (hh : D.Distinct) (lt : D.ht B.u < D.ht q.i)
    (once : ¬twice D (row q)) (hz : Z j = .single q) (no : ¬owned q)

def tripleHit (z : Bits) (d : F) (s : Signs) : ℕ :=
  if !ownCover (z 0+z 2) d (s 0) (s 1) &&
    (decide (z 1=0) && decide (z 3=0) && ((!s 0) == (s 2 != s 3))) then 1 else 0

theorem single_unowned : ∀ a b c d : F,
    32 * (∑ z : Bits, ∑ s : Signs, tripleHit z (lin a b c d z) s) ≤ 768 := by
  decide +kernel

theorem single_unowned_fresh :
    16 * (∑ z : Option (Fin 4) → F, ∑ s : Signs, tripleHit (z ∘ some) (z none) s) ≤ 768 := by
  decide +kernel

include hh once hz no
theorem triple_realized (ev : preliminary Z q x s)
    (hp : x (D.value q.k q.c) = x (row q)) (ha : x (D.value q.i q.b) = x (row q)) :
    tripleHit (observe (rows B) x) (x (D.mark q.i)) (read B s) = 1 := by
  have hrow : x (row q) = x (D.value B.u B.a) + x (D.value B.t B.b) :=
    (congrArg x B.eq).trans (map_add _ _ _)
  have act := active_test Z q ev
  unfold tripleHit
  apply ite_eq_left
  refine Bool.and_eq_true_iff.mpr ⟨bool_neg (fun cover => ev.1 ?_),?_⟩
  · rw [hz]
    exact owner_paid q x s (hp.trans hrow) (ha.trans hrow) act cover
  rcases ev.2 with ⟨pc,y,owner,off⟩|⟨B',h⟩
  · exact (no ⟨y,owner.symm⟩).elim
  rw [B'.unique_single hh once B] at h
  have sg := h.2.2.2.1
  unfold evenSigns at sg
  rw [flip_flag] at sg
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.2.1,decide_eq_true h.2.2.1⟩,
    beq_iff_eq.mpr (parity₁ _ _ _ sg)⟩

include reg lt
theorem triple_count [Fintype R] [DecidableEq R] {r : R → A}
    (fr : D.Fresh r) (lo : ∀ i, D.Below (D.ht q.i) (r i))
    (z : (R → F) → Bits) (d : (R → F) → F)
    (he : ∀ x, z (observe r x) = observe (rows B) x)
    (hd : ∀ x, d (observe r x) = x (D.mark q.i))
    (k : ℕ) (n : 16384 * 2 / (2:ℝ)^(Fintype.card R+6) = k) :
    remainingCount Z q ≤ ((k * ∑ w, ∑ s, tripleHit (z w) (d w) s : ℕ) : ℝ) := by
  let u := fun w => value (z w)
  let g := fun w s => (tripleHit (z w) (d w) s : ℝ)
  have f := D.adjoin_fresh fr (D.top q.i q.b) (D.bound _) lo
  have f' := D.adjoin_fresh f (D.top q.k q.c) (D.bound _) (by
    rintro (_|i)
    · exact value_below_of_lt _ q.earlier
    exact fun l hl => lo i l (q.earlier.le.trans hl))
  have h := D.oriented_table reg.complete f' (ids B) (signs_inj B lt)
    (tags B) (foldRows u g)
  rw [tally_foldRows] at h
  simp only [Fintype.card_option,Fintype.card_fin,add_assoc] at h
  refine remaining_pre.trans ?_
  rw [←norm_count (fun w s => tripleHit (z w) (d w) s) k n]
  erw [← h,preCount,chargeMean,←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  change miss (D.mark j) x * ind (preliminary Z q x s) ≤
    if x (D.value q.k q.c) = u (observe r x) then
      if x (D.value q.i q.b) = u (observe r x) then g (observe r x) (read B s) else 0 else 0
  have nn : 0 ≤ g (observe r x) (read B s) := by unfold g; positivity
  by_cases hact : x (D.mark j) = 0
  swap
  · simp only [miss,ind,ite_eq_right hact,zero_mul]
    split_ifs <;> first | exact nn | exact le_rfl
  by_cases ev : preliminary Z q x s
  swap
  · rw [ind,ite_eq_right ev,mul_zero]
    split_ifs <;> first | exact nn | exact le_rfl
  have xa : x (D.value q.i q.b) = x (row q) := by
    rw [row,map_add,active_test Z q ev,zero_add]
  have xp : x (D.value q.k q.c) = x (row q) := by
    have eq := hact
    rw [q.pair,map_add] at eq
    rw [←xa,←cancel_left eq.symm,zero_add]
  have xu : x (row q) = u (observe r x) := by unfold u;rw [he]; exact row_read B x
  rw [ite_eq_left (xp.trans xu),ite_eq_left (xa.trans xu)]
  unfold g
  rw [hd,he,triple_realized B hh once hz no ev xp xa]
  simp [miss,ind,ev,hact]


theorem unowned_bound : remainingCount Z q ≤ 768 := by
  rcases span_or_fresh (independent B hh) (D.mark_below q.i) with ⟨w,eq⟩|fr
  · let d := lin (w 0) (w 1) (w 2) (w 3)
    have h := triple_count B reg hh lt once hz no (independent B hh) (below_rows B lt) id d
      (fun _ => rfl) (fun x => by rw [eq,observe_lin]) 32 (by norm_num)
    exact h.trans (by exact_mod_cast single_unowned (w 0) (w 1) (w 2) (w 3))
  have h := triple_count B reg hh lt once hz no fr (by
      rintro (_|i)
      · exact D.mark_lower _
      exact below_rows B lt i)
      (fun v => v ∘ some) (fun v => v none) (fun _ => rfl) (fun _ => rfl) 16 (by norm_num)
  exact h.trans (by exact_mod_cast single_unowned_fresh)
end Reservations.Selection.System.Transfer.OneHigh
#print axioms Reservations.Selection.System.Transfer.OneHigh.unowned_bound
