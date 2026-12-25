import Reservations.IsoTodayHalf
import Reservations.TransferOnePaired
/-!
# §13, the complete-pair incidence at the opposite owner

The actual primary may omit a triple funded by one of its own slots.
Retain all uncovered active triples on the single representation.
The fourteen-cell upper bound is unchanged. The third strict saving
still applies since its lower witness is inactive.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical UpperPanel
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M y : J} {d : Bool} {q : D.SinglePair j} {Z : D.Family}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct) (hz : Z j = .single q) (hp : ¬D.pairedChild j)
    (hi : D.height (D.mark q.k) < D.ht q.i)
    (pair : D.mark q.k + D.mark q.i = D.value M d)

def pairedUnion (Z : D.Family) (q : D.SinglePair j) (x : Mask A) (s : J → Bool) : Prop :=
  primary Z j x s ∨
    (¬(Z j).protectedAt x s ∧ ∃ B : RowPair D (row q), activeTriple q B.u B.t B.a B.b x s)

def pairedBudget (q : D.SinglePair j) : ℕ :=
  if ∃ y, D.mark y = row q then 1664 else 512

include reg hh hz hp hi pair

theorem admitted (act : x (D.mark j) = 0) (ev : pairedUnion Z q x s) :
    OnePaired.hit (observe (OnePaired.rows q M d) x) (OnePaired.signs q M d s) = 1 := by
  have once := Third.single_at reg hh q hi pair
  let B : RowPair D (row q) := ⟨q.i,M,!q.b,d,Third.below reg hh q hi pair,Third.eq_pair q pair⟩
  rcases ev with a|⟨off,W,h⟩
  · exact OnePaired.accepted reg hh hz once hi pair x s act
      (preliminary_contains reg hh q hz hp ⟨_,_,_,_,B.lt,B.eq⟩ a)
  rw [W.unique_single hh once B] at h
  obtain ⟨active,a,b,sg⟩ := h
  have xp : x (D.value q.k q.c) = x (D.value q.i q.b) := by
    rw [q.pair,map_add] at act
    exact add_left_cancel (act.trans (double_zero _).symm)
  unfold OnePaired.hit
  apply ite_eq_left
  refine ⟨act,?_,?_,.inr ⟨a,b,?_⟩⟩
  · change x (D.value M d) = x (D.mark q.i)
    rw [← pair,map_add,active,zero_add]
  · intro h
    rw [hz] at off
    exact off (owner_paid q x s xp rfl active h)
  change evenSigns q.k q.i M (!q.c) (!q.b) d s at sg
  unfold evenSigns at sg
  rw [flip_flag,flip_flag] at sg
  exact parity₁ _ _ _ sg

theorem disjoint_third (h : Third.event Z q M x s) : ¬pairedUnion Z q x s := by
  rintro (p|⟨_,W,act⟩)
  · exact Third.primary_off reg hh q hz hp hi pair h p
  let B : RowPair D (row q) := ⟨q.i,M,!q.b,d,Third.below reg hh q hi pair,Third.eq_pair q pair⟩
  rw [W.unique_single hh (Third.single_at reg hh q hi pair) B] at act
  exact h.1.2.2 act.2.2.1

theorem paired_owned (mark : D.mark y = row q) :
    counted D j (pairedUnion Z q) ≤ 1664 := by
  let f : Draw J A := fun x s => ind (pairedUnion Z q x s)
  let g : Draw J A := fun x s => ind (Third.event Z q M x s)
  let grid : Draw J A := fun x s =>
    (OnePaired.hit (observe (OnePaired.rows q M d) x) (OnePaired.signs q M d s) : ℝ)
  have mn := OnePaired.mean hh (Third.below reg hh q hi pair) reg d
  have e : D.mean grid = 14/256 := mn
  have cmp : D.chargeMean j (fun x s => f x s + g x s) ≤ 2 * D.mean grid := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    apply D.mean_mono
    intro x s
    have nn : 0 ≤ grid x s := Nat.cast_nonneg _
    by_cases act : x (D.mark j) = 0
    swap
    · simpa [miss,ind,act] using nn
    by_cases third : Third.event Z q M x s
    · have acc := OnePaired.accepted reg hh hz (Third.single_at reg hh q hi pair) hi pair x s act
        (Third.in_preliminary reg hh q hz hi pair mark third)
      simp [miss,ind,act,f,g,grid,acc,third,disjoint_third reg hh hz hp hi pair third]
    by_cases ev : pairedUnion Z q x s
    · simp [miss,ind,act,f,g,grid,third,ev,admitted reg hh hz hp hi pair act ev]
    simpa [miss,ind,act,f,g,third,ev] using nn
  rw [D.charge_add,e] at cmp
  have low : 1/128 ≤ D.chargeMean j g := Third.mass reg hh q hi pair Z
  change 16384 * D.chargeMean j f ≤ _
  linarith only [low,cmp]

theorem paired_unowned (off : ¬∃ y, D.mark y = row q) :
    counted D j (pairedUnion Z q) ≤ 512 := by
  let B : RowPair D (row q) := ⟨q.i,M,!q.b,d,Third.below reg hh q hi pair,Third.eq_pair q pair⟩
  have once := Third.single_at reg hh q hi pair
  apply half_bound reg hh (Third.below reg hh q hi pair) (Third.eq_pair q pair)
  intro x s hit
  rw [← hz]
  rcases hit with on|⟨un,W,h⟩
  · refine ⟨on.1,?_⟩
    rcases single_local reg hh q hz hp once B on with ⟨_,y,eq,_⟩|t
    · exact (off ⟨y,eq.symm⟩).elim
    exact ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1⟩
  rw [W.unique_single hh once B] at h
  exact ⟨un,h⟩

omit pair in
theorem paired_count (rep : D.Represented (row q)) :
    counted D j (pairedUnion Z q) ≤ pairedBudget q := by
  obtain ⟨M,d,e⟩ := high_paired q reg hh hi rep
  unfold pairedBudget
  split
  next own =>
    obtain ⟨y,mark⟩ := own
    norm_num
    exact paired_owned reg hh hz hp hi e mark
  next off =>
    norm_num
    exact paired_unowned reg hh hz hp hi e off

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.paired_count
