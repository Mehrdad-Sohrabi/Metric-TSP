import Reservations.QSingleFlow
/-! # §13. Allow either of the two positive-sign orientations at a single paired owner -/
noncomputable section
namespace Reservations.Selection.System.Transfer.PartnerCharge
open Finset Parity LocalBits Classical Isolated UpperPanel FixedShares SharedBits
set_option maxHeartbeats 3800000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k i M : J} {d b : Bool} {Z : D.Family} {q : D.SinglePair j}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct) (hz : Z j = .single q)
    (low : D.ht q.i < D.height (D.mark q.k))
    (pair : D.mark q.k + D.mark q.i = D.value M d)


def turn (Z : D.Family) (q : D.SinglePair j) (x : Mask A) (s : J → Bool) :=
  ¬(Z j).protectedAt x s ∧ ∃ M d, D.mark q.k + D.mark q.i = D.value M d ∧
    activeTriple q q.i M (!q.b) d x s

def wide (Z : D.Family) (q : D.SinglePair j) (x : Mask A) (s : J → Bool) :=
  preliminary Z q x s ∨ turn Z q x s

theorem widen (h : unionAt Z q x s) : wide Z q x s := by
  rcases h with pre|h
  · exact .inl pre
  obtain ⟨M,d,e,m,sg⟩ := h.2.2.2.2.2
  have no : s q.i ≠ !q.b := by rw [h.2.2.2.1];cases q.b <;> decide
  refine .inr ⟨h.1,M,d,e,h.2.1,h.2.2.1,m,?_⟩
  simp only [evenSigns,no,h.2.2.2.2.1,sg,decide_false,decide_true,pop]
  decide

include hh pair in
theorem turned (h : turn Z q x s) : activeTriple q q.i M (!q.b) d x s := by
  obtain ⟨_,i,b,eq,z⟩ := h
  obtain ⟨rfl,rfl⟩ := value_inj hh (pair.symm.trans eq)
  exact z

include reg hh hz low pair
theorem wide_hit (once : ¬twice D (row q)) (act : x (D.mark j) = 0)
    (h : wide Z q x s) :
    OnePaired.hit (observe (OnePaired.rows q M d) x) (OnePaired.signs q M d s) = 1 := by
  rcases h with pre|h
  · exact OnePaired.accepted_low reg hh hz once low pair x s act pre
  have xp : x (D.value q.k q.c) = x (D.value q.i q.b) := by
    rw [q.pair,map_add] at act
    exact add_left_cancel (act.trans (double_zero _).symm)
  obtain ⟨a,c,m,e⟩ := turned hh pair h
  unfold OnePaired.hit
  apply ite_eq_left
  refine ⟨act,?_,?_,.inr ⟨c,m,?_⟩⟩
  · change x (D.value M d) = x (D.mark q.i)
    rw [← pair,map_add,a,zero_add]
  · intro light
    have f := h.1
    rw [hz] at f
    exact f (owner_paid q x s xp rfl a light)
  unfold evenSigns at e
  rw [flip_flag,flip_flag] at e
  exact parity₁ _ _ _ e

theorem wide_bound (once : ¬twice D (row q)) :
    counted D j (wide Z q) ≤ 1792 := by
  rw [counted,chargeMean,← mul_assoc]
  let f : Draw J A := fun x s =>
    (OnePaired.hit (observe (OnePaired.rows q M d) x) (OnePaired.signs q M d s) : ℝ)
  have top := OnePaired.low_top reg hh low pair
  have e : D.mean f = 14/256 := OnePaired.mean_low hh (low.trans_eq top.symm)
    (top.trans_lt (top_le reg hh q.k)) reg d
  refine le_trans (mul_le_mul_of_nonneg_left (D.mean_mono (g:=f) ?_) (by norm_num)) ?_
  · intro x s
    have nn : 0 ≤ f x s := by unfold f;positivity
    by_cases a : x (D.mark j) = 0
    · by_cases v : wide Z q x s
      · simp only [miss,ind_oneP a,ind_oneP v,f,wide_hit reg hh hz low pair once a v,
          Nat.cast_one,one_mul,le_refl]
      rw [ind_zeroP v,mul_zero]
      exact nn
    rw [miss,ind_zeroP a,zero_mul]
    exact nn
  rw [e]
  norm_num

theorem wide_unowned (once : ¬twice D (row q)) (none : ¬∃ y, D.mark y = row q) :
    counted D j (wide Z q) ≤ 512 := by
  have lt := low.trans_eq (OnePaired.low_top reg hh low pair).symm
  have e := Third.eq_pair q pair
  let B : RowPair D (row q) := ⟨M,q.i,d,!q.b,lt,e.trans (add_comm _ _)⟩
  apply reverse_half reg hh lt e
  intro x s h
  rw [←hz]
  rcases h with ⟨off,cut|⟨W,ev⟩⟩|t
  · obtain ⟨_,y,h,_⟩ := cut
    exact (none ⟨y,h.symm⟩).elim
  · rw [W.unique_single hh once B] at ev
    obtain ⟨a,b,c,g,_⟩ := ev
    refine ⟨off,a,c,b,?_⟩
    unfold evenSigns
    rw [add_right_comm]
    exact g
  exact ⟨t.1,turned hh pair t⟩

end Reservations.Selection.System.Transfer.PartnerCharge
#print axioms Reservations.Selection.System.Transfer.PartnerCharge.wide_bound
#print axioms Reservations.Selection.System.Transfer.PartnerCharge.wide_unowned
