import Reservations.PrimaryLocalPivots
/-!
# Counts on the actual uniform mask law (§13)
For each admitted linear form and for the fresh-coordinate case,
the expectation is exactly the integer tally over 16384 trials.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel
open Finset Parity Classical LocalBits
set_option maxHeartbeats 4300000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} (P : ResidualPair D (row q))
    (lt : D.ht P.k < D.ht q.i) (reg : D.Regular) (hh : D.Distinct)

def model (cert special cut : Bool) (x : Mask A) (s : J → Bool) : ℝ :=
  if x (D.value q.k q.c) = x (row q) then
    if x (D.value q.i q.b) = x (row q) then
      (hits cert special cut (observe P.rows x) (x (D.mark q.i)) (coins P s) : ℝ)
    else 0
  else 0

def res (x : PanelState) : F := x none + x (some 0)
theorem observed_res (x : Mask A) : x (row q) = res (observe P.rows x) :=
  (congrArg x P.left).trans (map_add _ _ _)

include lt in
theorem rows_low : ∀ i, D.Below (D.ht q.i) (P.rows i) := by
  rintro (_|i)
  · exact value_below_of_lt _ lt
  exact D.pair_lower _ _ (P.tk.trans lt) (P.zk.trans lt) i

include lt reg hh
theorem frequency (t : Shape) (eq : D.mark q.i = value P t) (cert special cut : Bool) :
    16384 * 2 * D.mean (model P cert special cut) = (count cert special cut t.read : ℝ) := by
  let g : PanelState → Coins → ℝ := fun w s => (hits cert special cut w (t.read w) s : ℝ)
  have h := observed reg hh P lt (P.fresh hh) (rows_low P lt) res g
  have same : model P cert special cut = fun x s =>
      if x (D.value q.k q.c) = res (observe P.rows x) then
        if x (D.value q.i q.b) = res (observe P.rows x) then g (observe P.rows x) (coins P s) else 0
      else 0 := by
    funext x s
    simp only [model,observed_res P,eq,form_read,g]
  rw [same,h]
  simp only [count,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,tally,g,Fintype.card_option,
    Fintype.card_fin]
  ring_nf
  congr 1
  refine sum_congr (by ext i; simp) fun w _ => ?_
  exact sum_congr (by ext i; simp) (fun _ _ => rfl)

theorem frequency_free (fresh : D.Fresh (adjoin (D.mark q.i) P.rows)) :
    16384 * 2 * D.mean (model P false false true) = 1984 := by
  let r := adjoin (D.mark q.i) P.rows
  have lo : ∀ i, D.Below (D.ht q.i) (r i) := by
    rintro (_|i)
    · exact D.mark_lower _
    exact rows_low P lt i
  let b : (Option (Option (Fin 4)) → F) → F := fun w => res (w ∘ some)
  let g : (Option (Option (Fin 4)) → F) → Coins → ℝ := fun w s =>
    (hits false false true (w ∘ some) (w none) s : ℝ)
  have h := observed reg hh P lt fresh lo b g
  have same : model P false false true = fun x s =>
      if x (D.value q.k q.c) = b (observe r x) then
        if x (D.value q.i q.b) = b (observe r x) then g (observe r x) (coins P s) else 0
      else 0 := by
    funext x s
    unfold model
    rw [observed_res P]
    rfl
  rw [same,h]
  trans (freeCount:ℝ)
  · simp only [freeCount,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,tally,g,Fintype.card_option,
      Fintype.card_fin]
    ring_nf
    congr 1
    refine sum_congr (by ext i; simp) fun w _ => ?_
    exact sum_congr (by ext i; simp) (fun _ _ => rfl)
  rw [free_check]
  norm_num

#print axioms frequency
#print axioms frequency_free
end Reservations.Selection.System.Transfer.UpperPanel
