import Reservations.DonorAdvanceSkyCross

/-! # §13. High primary capacity with one or two ordinary requests -/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel.Sky
open Finset Parity Classical LocalBits FixedShares FixedShares.PortLaw
  DonorTickets DonorGeometry SharedBits PartnerCharge
open Cover.CycleTree (Represents)
set_option maxHeartbeats 6500000
set_option maxRecDepth 18500
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k i : J} {b : Bool} {Z : D.Family}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    {P : ResidualPair D (row q)} {t : Option Shape} {raw : J → ℕ}
    (reg : D.Regular) (hh : D.Distinct)

def firstEvent (P : ResidualPair D (row q)) (t : Option Shape) : SharedBits.Event J A := fun x s =>
  paid P t x s ∧ ((∃ r, D.mark r = row q) ∨ x (D.mark P.k) = 0)

def secondEvent (P : ResidualPair D (row q)) (t : Option Shape) : SharedBits.Event J A := fun x s =>
  paid P t x s ∧ ¬(∃ r, D.mark r = row q) ∧ x (D.mark P.k) = 0 ∧
    x (D.value q.i q.b) = 0

theorem onLive (h : paid P t x s) (act : x (D.mark P.k) = 0)
    {r : Bool} (more : r = true → x (D.value q.i q.b) = 0) :
    panel P (overlap (certifiedAt t) r) res x s := by
  rw [P.owner,map_add] at act
  refine ⟨h.1,h.2.1,?_⟩
  have cond : observe P.rows x (some 0) + observe P.rows x (some 2) = 0 ∧
      (r = true → res (observe P.rows x) = 0) := ⟨act,fun e => h.2.1.symm.trans (more e)⟩
  rw [overlap,ite_eq_left cond]
  exact h.2.2

variable (g : Good q) (fit : Fits P t)
include reg hh g fit
theorem capacity : ticks D (firstEvent P t) + ticks D (secondEvent P t) ≤ (cap t : ℝ) := by
  have no := not_fu g fit
  by_cases yes : ∃ r, D.mark r = row q
  · have empty : ticks D (secondEvent P t) = 0 := by
      simp [ticks,secondEvent,yes,ind,D.mean_const]
    rw [empty,add_zero,←grid_cap t no]
    apply le_trans _ (count reg hh g fit (hits (certifiedAt t) false true) res)
    exact ticks_mono fun _ _ h => h.1
  refine le_trans ?_ (Nat.cast_le.mpr (grid_cross t no))
  rw [Nat.cast_add]
  apply add_le_add
  · apply le_trans _ (count reg hh g fit (overlap (certifiedAt t) false) res)
    exact ticks_mono fun _ _ h => onLive h.1 (h.2.resolve_left yes) (by simp)
  apply le_trans _ (count reg hh g fit (overlap (certifiedAt t) true) res)
  exact ticks_mono fun _ _ h => onLive h.1 h.2.2.1 (fun _ => h.2.2.2)

variable (rest : D.ChildRestriction) (hq : Z k = .single q) (off : ¬D.pairedChild k)
include rest hq off
theorem one (v : A) :
    primaryCount Z k + ticks D (request Z P t v) ≤ (cap t : ℝ) := by
  rw [←grid_cap t (not_fu g fit)]
  apply le_trans _ (count reg hh g fit (hits (certifiedAt t) false true) res)
  unfold primaryCount chargeMean ticks
  rw [←mul_assoc,show (16384:ℝ)*2 = 32768 by norm_num,←mul_add,←D.mean_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  change _ ≤ ind (paid P t x s)
  by_cases a : request Z P t v x s
  · simp [ind,a.2.2.2.1,a,a.1]
  rw [ind_zeroP a,add_zero]
  by_cases act : x (D.mark k) = 0
  · rw [show miss (D.mark k) x = 1 from ind_oneP act,one_mul]
    exact ind_imp (primary_mem reg hh g fit rest hq off act)
  rw [show miss (D.mark k) x = 0 from ind_zeroP act,zero_mul]
  exact ind_nonneg _

theorem two [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
    (adj : Adj Z k j) (other : Adj Z k i) (ne : j ≠ i) :
    primaryCount Z k + (ticks D (request Z P t (singletonRow D k j)) +
      ticks D (request Z P t (singletonRow D k i))) ≤ (cap t : ℝ) := by
  apply le_trans _ (capacity reg hh g fit)
  have first_ok (x : Mask A) (s : J → Bool) (act : x (D.mark k) = 0)
      (h : primary Z k x s) : firstEvent P t x s := by
    refine ⟨primary_mem reg hh g fit rest hq off act h,?_⟩
    rcases primary_local reg hh q hq off g.2.1.repr h with ⟨_,r,e,_⟩|⟨C,t⟩
    · exact .inl ⟨r,e.symm⟩
    right
    rcases P.cases_pair hh C with rfl|rfl <;> exact t.2.1
  let v := singletonRow D k j
  let w := singletonRow D k i
  unfold primaryCount chargeMean ticks
  rw [←mul_assoc,show (16384:ℝ)*2 = 32768 by norm_num,←mul_add,←mul_add,←mul_add,
    ←D.mean_add,←D.mean_add,←D.mean_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  dsimp only
  have first {v} (h : request Z P t v x s) : firstEvent P t x s := ⟨h.1,.inr h.2.2.2.2.1⟩
  have nn := ind_nonneg (secondEvent P t x s)
  by_cases a : request Z P t v x s
  · have np := a.2.2.2.1
    by_cases b : request Z P t w x s
    · have u := crossing reg hh hg g adj other ne a b
      have second : secondEvent P t x s := ⟨a.1,u.2,a.2.2.2.2.1,u.1⟩
      rw [ind_zeroP np,ind_oneP a,ind_oneP b,ind_oneP (first a),ind_oneP second,mul_zero,zero_add]
    rw [ind_zeroP np,ind_oneP a,ind_zeroP b,ind_oneP (first a),mul_zero,zero_add,add_zero]
    exact le_add_of_nonneg_right nn
  by_cases b : request Z P t w x s
  · rw [ind_zeroP b.2.2.2.1,ind_zeroP a,ind_oneP b,ind_oneP (first b),mul_zero,zero_add,zero_add]
    exact le_add_of_nonneg_right nn
  rw [ind_zeroP a,ind_zeroP b,zero_add,add_zero]
  by_cases h : primary Z k x s
  · by_cases act : x (D.mark k) = 0
    · rw [ind_oneP h,ind_oneP (first_ok x s act h)]
      rw [show miss (D.mark k) x = 1 from ind_oneP act,one_mul]
      exact le_add_of_nonneg_right nn
    simp only [miss,ind,ite_eq_right act,zero_mul]
    exact add_nonneg (ind_nonneg _) nn
  rw [ind_zeroP h,mul_zero]
  exact add_nonneg (ind_nonneg _) nn

end Reservations.Selection.System.Transfer.UpperPanel.Sky
#print axioms Reservations.Selection.System.Transfer.UpperPanel.Sky.two
