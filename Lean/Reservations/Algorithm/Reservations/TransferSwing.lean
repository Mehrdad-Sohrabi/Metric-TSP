import Reservations.TransferQuiet

/-!
# A single conflicting neighbor

All but one neighboring state are fixed by the corrected
translation. Any change of a zero-type demand must be on that
one singleton test outside the full regime. The actual identity
of the edge is fixed by the pivot and slot injectivity.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Allocation
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1550000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {i j k : J} {b : Bool} {l : ℕ} {δ : Mask A}
    {x y : Mask A} {s t : J → Bool}
    (u : Allocation Z) (a : Tickets D)

theorem max_ge (j : J) (r : J × J × Bool) (x : Mask A) (s : J → Bool) :
    u.edgeCharge j r x s ≤ u.edgeMax j x s := by
  have bd : BddAbove (Set.range fun r => u.edgeCharge j r x s) :=
    ⟨1,by rintro _ ⟨r,rfl⟩;exact (u.edge_limits _ _ _ _).2⟩
  exact le_ciSup bd r

theorem max_nn (j : J) (x : Mask A) (s : J → Bool) : 0 ≤ u.edgeMax j x s :=
  (u.edge_limits j (j,j,true) x s).1.trans (u.max_ge _ _ _ _)

theorem max_move (test : ∀ r, |u.edgeCharge j r x s - u.edgeCharge j r y t| ≤ 2/3) :
    |u.edgeMax j x s - u.edgeMax j y t| ≤ 2/3 := by
  have a : u.edgeMax j x s ≤ 2/3 + u.edgeMax j y t := by
    refine Real.iSup_le ?_ (add_nonneg (by norm_num) (u.max_nn j y t))
    intro r
    linarith only [(abs_le.mp (test r)).2,u.max_ge j r y t]
  have b : u.edgeMax j y t ≤ 2/3 + u.edgeMax j x s := by
    refine Real.iSup_le ?_ (add_nonneg (by norm_num) (u.max_nn j x s))
    intro r
    linarith only [(abs_le.mp (test r)).1,u.max_ge j r x s]
  exact abs_le.mpr ⟨by linarith only [b],by linarith only [a]⟩

variable (reg : D.Regular) (hh : D.Distinct) (rule : StateRule Z u.S)
    (h0 : number (Z j).code = 0)
include reg hh rule h0

theorem due_moves (past : Prior D j x y s t) (ne : u.due a j x s ≠ u.due a j y t) :
    ¬unmarked D j ∧ ¬full D j y ∧ |u.due a j x s - u.due a j y t| ≤ 2/3 ∧
    ∃ k i b, level D k = level D j ∧ D.PairEventAt y t j k i b ∧
      x (D.value k false) ≠ y (D.value k false) := by
  by_cases un : unmarked D j
  · have eq := past ((a.read reg hh un).mono (Nat.succ_le_succ (top_le reg hh j).le))
    exact (ne (by rw [due,due,ite_eq_left un,ite_eq_left un,eq])).elim
  have main' := past (main_at reg hh Z (j:=j) (Nat.le_succ _))
  have off : ¬main Z j y t := by
    intro e
    have ex := main'.mpr e
    exact ne (((u.due_limits _ _ _ _).2.antisymm
      (u.get_main _ un (zero_not_protected h0) ex)).trans
      ((u.due_limits _ _ _ _).2.antisymm (u.get_main _ un (zero_not_protected h0) e)).symm)
  have off' : ¬main Z j x s := fun h => off (main'.mp h)
  have clear {p : Mask A} {q : J → Bool} (no : ¬main Z j p q) :
      u.due a j p q = u.edgeMax j p q := by
    rw [due,ite_eq_right un,ite_eq_right (zero_not_protected h0),
      ind_zeroP no,max_eq_right (u.max_nn _ _ _)]
  have nf : ¬full D j y := fun h => off (.inl ⟨h0,.inl h⟩)
  rw [clear off,clear off'] at ne ⊢
  refine ⟨un,nf,u.max_move ?_,?_⟩
  · intro r
    by_cases eq : u.edgeCharge j r x s = u.edgeCharge j r y t
    · rw [eq,sub_self,abs_zero]; norm_num
    exact (u.edge_moves reg hh rule r past eq).2.2.2 h0
  have ex : ∃ r, u.edgeCharge j r x s ≠ u.edgeCharge j r y t := by
    by_contra! eq
    exact ne (iSup_congr eq)
  obtain ⟨r,e⟩ := ex
  obtain ⟨same,ev,active,_⟩ := u.edge_moves reg hh rule r past e
  exact ⟨_,_,_,same,ev,active⟩

theorem shifted_due (lt : D.ht j < l) (z : Shift D l δ)
    (ne : u.due a j (x+δ) s ≠ u.due a j x s) :
    ¬unmarked D j ∧ ¬full D j x ∧ |u.due a j (x+δ) s - u.due a j x s| ≤ 2/3 ∧
    ∃ k i b, level D k = level D j ∧ D.PairEventAt x s j k i b ∧ D.ht k = l := by
  have same : Prior D j (x+δ) x s s := fun {_ _} h => z.same (h.mono lt) x s
  obtain ⟨mk,off,bd,k,i,b,tie,ev,diff⟩ := u.due_moves a reg hh rule h0 same ne
  refine ⟨mk,off,bd,k,i,b,tie,ev,?_⟩
  by_contra no
  apply diff
  rw [LinearMap.add_apply]
  rcases lt_or_gt_of_ne no with h|h
  · rw [z.low (a:=D.value k false) (fun n hn => (D.top k false).1 _ (h.trans_le hn)),add_zero]
  rw [z.fix k h,add_zero]

theorem variation (lt : D.ht j < l) (z : Shift D l δ) (d C : Bool) :
    D.stageMean j d C false (fun x s => |u.due a j (x+δ) s - u.due a j x s|) ≤ 1/16 := by
  by_cases change : ∃ x s, u.due a j (x+δ) s ≠ u.due a j x s
  swap
  · push Not at change
    simp only [change,sub_self,abs_zero,stageMean,mul_zero,D.mean_const]
    norm_num
  obtain ⟨x,s,moves⟩ := change
  obtain ⟨mk,_,_,k,i,b,tie,ev,htk⟩ := u.shifted_due a reg hh rule h0 lt z moves
  unfold unmarked at mk
  push Not at mk
  obtain ⟨M,own⟩ := mk
  have top : D.Top (D.ht M) (D.mark j) := by rw [own];exact D.height_top reg (hh.nz j)
  have low := seen_from_higher reg hh ev.2.2.1 tie.le
  have price (y : Mask A) (t : J → Bool) :
      |u.due a j (y+δ) t - u.due a j y t| ≤ 2/3 * quiet D j i b y t := by
    by_cases ne : u.due a j (y+δ) t = u.due a j y t
    · rw [ne,sub_self,abs_zero]
      exact mul_nonneg (by norm_num) (ind_nonneg _)
    obtain ⟨_,off,bd,k',i',b',_,ev',htk'⟩ := u.shifted_due a reg hh rule h0 lt z ne
    have kn := D.inj (htk'.trans htk.symm)
    subst k'
    obtain ⟨rfl,rfl⟩ := D.slot_unique hh (add_left_cancel
      (ev'.2.2.1.symm.trans ev.2.2.1))
    rw [show quiet D j i' b' y t = 1 from ind_oneP ⟨off,ev'.2.2.2⟩,mul_one]
    exact bd
  have est := D.stage_mono j d C false price
  rw [D.stage_mul] at est
  linarith only [est,quiet_mass reg hh top low b d C]

omit h0 in
theorem state_plan {N : J → Totals} (pay : u.Budget a N) :
    NeedsReadable (u.plan a reg hh pay) :=
  ⟨u.state_read reg hh rule a,fun j _ => u.state_read reg hh rule a j,
    fun _ h _ _ lt z => u.variation a reg hh rule h lt z⟩

end Reservations.Selection.System.Transfer.Allocation
#print axioms Reservations.Selection.System.Transfer.Allocation.state_plan
