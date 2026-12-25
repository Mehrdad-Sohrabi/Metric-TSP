import Reservations.ProposalTodayExample

/-!
# Scalar settlement for the head tables in §§8 and 12

The scalar obligation is reduced to two exceptional kinds of receipt.
The parameter t is the uncovered width, L is the omitted witness mass
and F is the actual continuation coefficient. On a surviving cell the
first obstruction cannot occur at all. On a removed cell the full
coefficient is always available. Any larger requested coefficient
must use either the assigned-member receipt, which charges L once, or
the capped receipt for a target of at most one half.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
open Column
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

def Choice (e b : ℝ) :=
  ∃ j : ℚ, e = (j:ℝ) ∧ (b = 0 ∨ b = (Sites.Low.coeff j:ℝ) ∨
    b = (capped j:ℝ) ∨ b = (Sites.Low.assignedCoeff j:ℝ))

def Cleared (e u T t L b F cost limit : ℝ) :=
  ∃ r : ℝ, Paid e u T L t b cost r ∧
    max 0 (b*(F*t) - (K:ℝ)*guaranteed e u T L t) ≤ (b-r)*(F*t)+cost ∧
    ∀ I H p : ℝ, 2*u+e ≤ I → H ≤ limit → 3.5 ≤ p →
      b*max 0 (H-p*e) ≤ r*max 0 (I-p*e) + max 0 (H-I)

def Enhanced (e b : ℝ) :=
  ∃ j : ℚ, e = (j:ℝ) ∧ 0 ≤ j ∧ j < 0.24 ∧ (Sites.Low.coeff j:ℝ) < b ∧
    ((b = (capped j:ℝ) ∧ j < 0.14) ∨ b = (Sites.Low.assignedCoeff j:ℝ))

variable {e b u T t L F : ℝ} {j : ℚ}

theorem full_nn (j : ℚ) : 0 ≤ (Sites.Low.coeff j:ℝ) := by
  apply Rat.cast_nonneg.mpr
  rw [Sites.Low.coeff,Sites.Low.lookup]
  split
  · exact le_rfl
  next z hz =>
    have h := List.mem_of_find?_eq_some hz
    exact (of_decide_eq_true (List.all_eq_true.mp Sites.Low.cuts _ h)).1

theorem out (hj : 0.24 ≤ j) : Sites.Low.assignedCoeff j = 0 := by
  have h : Sites.headRows.find? (fun r => decide (j < r.hi)) = none := by
    apply List.find?_eq_none.mpr
    intro z hz
    have g := List.all_eq_true.mp prices_checked z hz
    simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at g
    simp [((g.1.1.2).trans hj).not_gt]
  simp [Sites.Low.assignedCoeff,Sites.Low.lookup,h]

theorem larger (hc : Choice e b) (h : obstruction e u T b) : Enhanced e b := by
  obtain ⟨j,rfl,choice⟩ := hc
  have above := ordinary_clear h
  have hj := Rat.cast_nonneg.mp h.1
  have hp := (full_nn j).trans_lt above
  rcases choice with rfl|rfl|rfl|rfl
  · exact (lt_irrefl _ hp).elim
  · exact (lt_irrefl _ above).elim
  · have hu : j < 0.14 := by
      by_contra! hu
      have z : capped j = 0 := by unfold capped;split_ifs <;> first | rfl | linarith
      rw [z,Rat.cast_zero] at hp
      exact lt_irrefl _ hp
    exact ⟨j,rfl,hj,by linarith,above,.inl ⟨rfl,hu⟩⟩
  refine ⟨j,rfl,hj,?_,above,.inr rfl⟩
  by_contra! hu
  rw [out hu,Rat.cast_zero] at hp
  exact lt_irrefl _ hp

theorem after_full (hc : Choice e b) (h : chartFailure e b) : Enhanced e b := by
  obtain ⟨u,T,t,l,hn,he,hu,hi,hT,hl,_,_,_,_,first,_⟩ := h
  exact larger hc (u:=u) (T:=T) ⟨hn,he,hu,hi,hT,hl,first⟩

theorem clear (hc : Choice e b) (h : obstruction e u T b)
    (ht : 0 ≤ t) (hL : 0 ≤ L) (hf : 0 ≤ F) (hf' : F ≤ 1) :
    (0.28 < u ∧ Cleared e u T t L b F 0 0.5) ∨
    Cleared e u T t L b F (1.26*L) 0.845 := by
  obtain ⟨j,rfl,hj,he,_,c⟩ := larger hc h
  obtain ⟨hn,_,hu,hi,hT,hl,hb⟩ := h
  rcases c with ⟨rfl,hc'⟩|rfl
  · have high := lt_of_not_ge fun small => hb.not_ge (cap_bonus hj hc' hu small hT hl)
    obtain ⟨r,pay,credit⟩ := capped_receipt hj hc' hu hi hT hl L ht
    exact .inl ⟨high,r,pay,pay.remainder le_rfl ht hf hf',
      fun I H p hI hH hp => credit I H p hI hH (by linarith)⟩
  obtain ⟨r,pay,credit⟩ := assigned_receipt hj he hu hi hT hl hL ht
  exact .inr ⟨r,pay,pay.remainder (mul_nonneg (by norm_num) hL) ht hf hf',credit⟩

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.after_full
#print axioms Reservations.Exterior.Proposals.Small.Survivor.clear
