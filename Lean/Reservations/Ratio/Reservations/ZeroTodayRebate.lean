import Reservations.IsoTodayEdge
/-!
# §13. The 9/4 discount next to a tight E pair

At an ordinary boundary edge the type-one coverage test and the
type-zero triple payment together preclude the two zero mark bits.
Counting the remaining masks and signs costs at most 576 units in
either the dependent or the independent case.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData.Rebate
open Finset Parity LocalBits Classical Signed.Table Isolated
set_option maxHeartbeats 5600000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false

def pay (p H : F) (z : Base) (s : Coins) : ℕ :=
  if H = 0 ∧ z 1 = 0 then 0 else Isolated.indicator p H z s

def lineGrid (u v : F) (w : Option (Fin 4) → F) (s : Coins) :=
  pay (w none) (u*w (some 0)+v*w (some 1)) (w ∘ some) s

def planeGrid (w : Option (Option (Fin 4)) → F) (s : Coins) :=
  pay (w none) (w (some none)) (fun i => w (some (some i))) s

theorem line_sum : ∀ u v : F, ¬(u = 1 ∧ v = 1) →
    64 * (∑ w, ∑ s, lineGrid u v w s) ≤ 576 := by decide +kernel

theorem plane_sum : 32 * (∑ w, ∑ s, planeGrid w s) ≤ 576 := by decide +kernel

theorem sign_test : ∀ (a : F) (b c : Bool),
    protectedKey (digit a 0 b) (digit a 0 c) = false →
      Even (pop c + pop b + 1) := by decide +kernel

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j y i : J} {b : Bool} {q : D.SinglePair j}
    {x : Mask A} {s : J → Bool}
    (reg : D.Coordinates) (hh : D.Distinct)
    (lt : D.ht i < D.ht q.k) (different : q.i ≠ i)

def survives (q : D.SinglePair j) (i : J) (b : Bool) (x : Mask A) (s : J → Bool) :=
    eligible q i b x s ∧ ¬(x (D.mark q.k) = 0 ∧ x (D.mark q.i) = 0)

theorem ruled_out (bd : Boundary q y i b) (diff : q.i ≠ i)
    (h : eligible q i b x s) (off : ¬D.TripleEvent x s y) : survives q i b x s := by
  refine ⟨h,?_⟩
  rintro ⟨g,d⟩
  have eq : D.mark y = D.value q.k q.c + (D.value q.i q.b + D.value i b) := by
    rw [←Isolated.cancelR bd.link,q.pair,add_comm (D.value q.i q.b),add_assoc]
  have act : x (D.mark y) = 0 := by
    rw [←Isolated.cancelR bd.link,map_add,h.1,h.2.2.1,zero_add]
  have v := h.2.2.2.2.2
  unfold symbol at v
  rw [slot_equal q h,g,d] at v
  apply off
  refine ⟨act,q.k,q.i,i,q.c,q.b,b,fun e => q.earlier.ne (congrArg D.ht e.symm),
    fun e => bd.earlier.ne (congrArg D.ht e.symm),diff,eq,g,d,h.2.1,?_⟩
  simpa [h.2.2.2.1,pop] using sign_test _ _ _ v

theorem remaining (ev : survives q i b x s) :
    pay (x (D.value q.k q.c)) (x (D.mark q.k))
      (observe (D.pairRows q.i i q.b b) x)
      (fun t => decide (s (ids q i t) = tags q b t)) = 1 := by
  unfold pay
  have off : ¬ (x (D.mark q.k) = 0 ∧ observe (D.pairRows q.i i q.b b) x 1 = 0) := ev.2
  rw [ite_eq_right off]
  exact live_hit ev.1

def amount (q : D.SinglePair j) (i : J) (b : Bool) :=
  2 * D.mean (fun x s => ind (survives q i b x s))

theorem price_table {R U : Type} [Fintype R] [Fintype U] [DecidableEq R] [DecidableEq U]
    (reg : D.Coordinates) {r : R → A} (fr : D.Fresh r)
    (ix : U → J) (inj : Function.Injective ix) (signs : U → Bool)
    (g : (R → F) → (U → Bool) → ℕ) (k : ℕ)
    (cal : (16384:ℝ) / 2^(Fintype.card R + Fintype.card U) = k)
    (cap : k * (∑ w, ∑ t, g w t) ≤ 576)
    (bound : ∀ x s, survives q i b x s →
      g (observe r x) (fun t => decide (s (ix t) = signs t)) = 1) :
    32 * amount q i b ≤ 9/4 := by
  let f := fun w t => (g w t : ℝ)
  have h := D.oriented_table reg fr ix inj signs f
  have test : D.mean (fun x s => ind (survives q i b x s)) ≤
      tally f / (2:ℝ)^(Fintype.card R + Fintype.card U) := by
    rw [← h]
    apply D.mean_mono
    intro x s
    by_cases ev : survives q i b x s
    · simp [ind,ev,f,bound x s ev]
    rw [ind,ite_eq_right ev]
    exact Nat.cast_nonneg _
  have est : (16384:ℝ) * (tally f / 2^(Fintype.card R + Fintype.card U)) ≤ 576 := by
    rw [← mul_div_assoc,mul_div_right_comm,cal]
    simp only [f,tally,← Nat.cast_sum,← Nat.cast_mul]
    refine (le_of_eq ?_).trans ((Nat.cast_le.mpr cap).trans (by norm_num))
    apply congrArg Nat.cast
    apply congrArg (k * ·)
    refine sum_congr (by ext t; simp) fun z _ => ?_
    exact sum_congr (by ext t; simp) (fun _ _ => rfl)
  unfold amount
  linarith only [test,est]

theorem same_reduced (reg : D.Coordinates) (hh : D.Distinct) (q : D.SinglePair j)
    (b : Bool) : 32 * amount q q.i b ≤ 9/4 := by
  have fr := D.pair_fresh hh (show q.i ≠ q.k from fun e => q.earlier.ne (congrArg D.ht e)) b q.c
  refine price_table reg fr (fun _ : Fin 1 => q.i) (fun _ _ _ => Subsingleton.elim ..)
    (fun _ => b) sameGrid 512 (by norm_num) (by decide +kernel) ?_
  intro x s hit
  have ev := hit.1
  have sn := ev.2
  have ha : x (D.value q.i q.b) = 0 := by
    by_cases a : q.b = b
    · rw [a,sn.2.1]
    have neq : q.b = !b := by cases b <;> cases m : q.b <;> simp_all
    rw [neq,← D.mark_partner,map_add,sn.1,sn.2.1,add_zero]
  have xp := (slot_equal q ev).trans ha
  have hk : x (D.mark q.k) ≠ 0 := fun eq => ev.2.2.2.2.1 ⟨xp,eq⟩
  simp [sameGrid,observe,pairRows,sn.1,sn.2.1,sn.2.2.1,hk,xp]

include reg hh lt different
theorem paid (avoid : ∀ u v : F, W q ≠ D.plane i b u v) :
    32 * amount q i b ≤ 9/4 := by
  have hf : Function.Injective (ids q i) := D.classify3 different q.earlier lt
  rcases split_basis (D.pair_fresh hh different q.b b)
    (D.mark_below q.k) with ⟨w,h⟩|fr
  · have f := D.single_fresh hh different q.earlier lt q.c q.b b
    have test := line_sum _ _ (ordinary_coefficients avoid w h)
    refine price_table reg f (ids q i) hf (tags q b) (lineGrid (w 0) (w 1))
      64 (by norm_num) test ?_
    intro x s ev
    have ok := remaining ev
    rw [read_mark w h ev.1] at ok
    exact ok
  have h0 := D.adjoin_fresh fr (D.top q.k q.c) (D.bound _)
    (by
      rintro (_|t)
      · exact D.mark_lower _
      exact D.pair_lower _ _ q.earlier lt t)
  refine price_table reg h0 (ids q i) hf (tags q b) planeGrid
    32 (by norm_num) plane_sum ?_
  exact fun _ _ ev => remaining ev

end Reservations.Selection.System.Transfer.ZeroData.Rebate
#print axioms Reservations.Selection.System.Transfer.ZeroData.Rebate.paid
#print axioms Reservations.Selection.System.Transfer.ZeroData.Rebate.ruled_out
